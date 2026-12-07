"""Freeze discovery, execute feedback stacks, and publish reflected status."""
from collections import defaultdict
import fcntl
import json
import math
import multiprocessing
from multiprocessing.connection import wait
import os
from pathlib import Path
import signal
from subprocess import TimeoutExpired
from tempfile import NamedTemporaryFile
import threading
import time

from stage1.inputs import sha256
from stage1.result import read_stage1

from . import discovery, roles
from .builtins import BuiltinContracts
from .graph import WorkGraph
from .inputs import Materials, digest
from .result import (CHECKPOINT_VERSION, RESULT_VERSION, current_review, pack_checkpoint, read_checkpoint,
                     resolve_statuses, restore_function_views)
from .scheduler import FIRST, Scheduler, task

VERSION = CHECKPOINT_VERSION
DEFAULT_CONTRACTS = Path(__file__).resolve().parents[1] / "stage2" / "contracts"


class Deadline(Exception):
    pass


def save(path, state):
    temporary = None
    try:
        with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as stream:
            temporary = Path(stream.name)
            json.dump(pack_checkpoint(state), stream, ensure_ascii=False, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def task_limit(job, timeout, allowance):
    kind = job[0]["kind"]
    if kind == "write":
        return allowance
    return min(allowance, timeout) if kind == "discover" else timeout


def perform(job, graph, records, materials, store, factory, timeout, max_chars, allowance, on_partial=None):
    started = time.monotonic()
    kind, ident = job[0]["kind"], job[0]["function_id"]
    allotted = task_limit(job, timeout, allowance)
    request_timeout = timeout
    limited = kind in FIRST and allotted == allowance
    activity = f"{kind} 等待模型或准备材料"
    timer = threading.current_thread() is threading.main_thread() and not signal.getitimer(signal.ITIMER_REAL)[0]

    def expire(*_):
        raise Deadline()

    def on_action(action, response):
        nonlocal activity
        query = {k: str(action[k])[:130] for k in ("path", "start", "query") if k in action}
        activity = f"{kind} {action.get('tool', 'invalid')} {query}"
        if isinstance(response, dict) and "error" in response:
            activity += f" 校验反馈 {response['error'][:140]}"

    def timed_factory(role, function_id):
        model = factory(role, function_id)

        def call(messages, *, timeout):
            remaining = allotted - (time.monotonic() - started)
            if remaining <= 0:
                expire()
            return model(messages, timeout=min(request_timeout, timeout, remaining))

        return call

    result, previous = {}, None
    try:
        if allotted <= 0:
            expire()
        if timer:
            previous = signal.signal(signal.SIGALRM, expire)
            signal.setitimer(signal.ITIMER_REAL, allotted)
        if kind == "discover":
            scoped = {**job[0], "outgoing": graph.outgoing[ident]}
            value = discovery.discover(scoped, graph.nodes, materials, timed_factory, "", allotted,
                                       on_action=on_action)
            result = {"value": value, "telemetry": value.get("telemetry", [])}
        else:
            builtins = {}
            for task_item in job:
                function = task_item["function_id"]
                builtin = records[function].get("builtin")
                if builtin is None:
                    builtin = store.collect(graph.outgoing[function], graph.nodes, materials.stage1["provenance"],
                                            materials.compile_args, materials.alias, ambiguous=materials.ambiguous)
                builtins[function] = builtin
            def publish_partial(payload):
                if on_partial:
                    on_partial({**payload, "builtins": builtins, "partial": True, "seconds": 0})

            offsets = {item["function_id"]: records[item["function_id"]].get(
                "submission_errors", {}).get(item["task_id"], {}).get("attempts", 0) for item in job}
            result = roles.execute_batch(job, graph, records, materials, builtins, timed_factory, timeout=allotted,
                                         max_chars=max_chars, on_action=on_action,
                                         on_partial=publish_partial, submission_errors=offsets)
            result["builtins"] = builtins
        if time.monotonic() - started >= allotted:
            expire()
    except (OSError, ValueError, RuntimeError, TimeoutError, TimeoutExpired, Deadline) as exc:
        expired = isinstance(exc, Deadline) or time.monotonic() - started >= allotted
        timed_out = expired or isinstance(exc, (TimeoutError, TimeoutExpired))
        result = {"error": (f"首次补边和写作累计达到限时。最后活动 {activity}。" if expired and limited
                            else f"任务会话超时。最后活动 {activity}。" if timed_out else str(exc)),
                  "runtime_reason": "first_draft_budget" if expired and limited
                                    else "timeout" if timed_out else getattr(exc, "kind", "request_failure"),
                  "first_draft_expired": expired and limited}
        if telemetry := getattr(exc, "telemetry", None):
            result["telemetry"] = telemetry
    finally:
        if previous is not None:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous)
    return {**result, "seconds": time.monotonic() - started, "activity": activity}


def worker(connection, args):
    try:
        connection.send(perform(*args, on_partial=connection.send))
    except KeyboardInterrupt:
        connection.send({"interrupted": True})
    except (KeyError, TypeError, AttributeError) as exc:
        connection.send({"internal_error": f"{type(exc).__name__}: {exc}"})
    finally:
        connection.close()


def execute_batch(args, settled):
    if len(args) == 1:
        settled(0, perform(*args[0], on_partial=lambda value: settled(0, value)))
        return
    context = multiprocessing.get_context("fork")
    children = {}
    try:
        for index, argument in enumerate(args):
            receive, send = context.Pipe(duplex=False)
            process = context.Process(target=worker, args=(send, argument))
            process.start()
            send.close()
            children[receive] = (index, process, time.monotonic())
        pending = set(children)
        while pending:
            for receive in wait(pending, timeout=0.2):
                index, process, started = children[receive]
                try:
                    result = receive.recv()
                except EOFError:
                    result = {"error": "角色进程未交付结果。", "runtime_reason": "model_request_failure", "seconds": time.monotonic() - started}
                if not result.get("partial"):
                    pending.remove(receive)
                if result.get("interrupted"):
                    raise KeyboardInterrupt()
                if "internal_error" in result:
                    raise RuntimeError(f"stage-two worker failed: {result['internal_error']}")
                settled(index, result)
            for receive in list(pending):
                index, process, started = children[receive]
                job, *_, timeout, _, allowance = args[index]
                limit = task_limit(job, timeout, allowance)
                elapsed = time.monotonic() - started
                if elapsed >= limit + 2:
                    process.kill()
                    result = {"error": "角色进程超时。最后活动为等待角色结果。",
                              "seconds": limit, "runtime_reason": "timeout", "first_draft_expired": job[0]["kind"] in FIRST and limit == allowance}
                    pending.remove(receive)
                    settled(index, result)
    finally:
        for receive, (_, process, _) in children.items():
            if process.is_alive():
                process.terminate()
            process.join(timeout=0.5)
            if process.is_alive():
                process.kill()
                process.join()
            receive.close()


def discovery_jobs(graph, records, limit, workers):
    remaining = workers if limit is None else min(workers, limit - len(records))
    if remaining <= 0:
        return []
    jobs = []
    # A target reached through a newly added edge must be ranked before later layers are admitted.
    for group in graph.groups.values():
        for ident in group:
            if ident not in records:
                jobs.append(task("discover", ident, group))
                if len(jobs) == remaining:
                    return jobs
        if jobs and any(ident in graph.scope["entry_ids"] for ident in group):
            return jobs
    return jobs


def commit_discovery(records, graph, materials, item, result):
    ident = item["function_id"]
    error, value = result.get("error"), result.get("value")
    if error:
        value = {"proposals": [], "sites": {}, "gaps": [{"kind": "discovery_failed", "reason": error}],
                 "function_coverage": {"status": "unverified", "reason": error}}
    proposals = value.get("proposals", [])
    if any(not graph.proposal(ident, proposal, materials) for proposal in proposals):
        value = {**value, "proposals": [],
                 "gaps": [*value.get("gaps", []), {"kind": "rejected_edges", "reason": "invalid discovery evidence"}],
                 "function_coverage": {"status": "unverified", "reason": "invalid discovery evidence"}}
    records[ident]["discovery"] = value


def remaining_budget(records, job, first_draft_seconds):
    return sum(max(0, first_draft_seconds - records[item["function_id"]]["spent_seconds"]) for item in job)


def charge_budget(records, job, first_draft_seconds, seconds):
    remaining = remaining_budget(records, job, first_draft_seconds)
    if not remaining:
        return
    spent = min(remaining, seconds)
    for item in job:
        row = records[item["function_id"]]
        allowance = first_draft_seconds - row["spent_seconds"]
        row["spent_seconds"] = min(first_draft_seconds, row["spent_seconds"] + spent * allowance / remaining)


def task_reference(item):
    names = ("task_id", "kind", "function_id", "component_members", "frame_id", "tag", "spec_version")
    return {name: item[name] for name in names if name in item}


def event(job, result, allowance):
    refs = [task_reference(item) for item in job]
    payload = {key: result[key] for key in (
        "seconds", "activity", "telemetry", "inputs_sha256", "consulted_materials", "error",
        "runtime_reason", "first_draft_expired", "format_errors"
    ) if key in result}
    if job[0]["kind"] in FIRST:
        payload["allowance_seconds"] = allowance
    return {"task": refs[0], **({"batch": refs} if len(refs) > 1 else {}), **payload}


def project(state, graph, materials):
    state["run"]["material_warnings"] = graph.material_warnings
    records = state["records"]
    missing = defaultdict(list)
    for row in graph.coverage_gaps:
        missing[row["caller"]].append(row.get("gap_id") or "gap-" + digest(row)[:24])
    for call_id, row in graph.calls.items():
        if row["kind"] == "internal" and row["caller"] in records and row["callee"] in records:
            if records[row["caller"]].get("published_supplies", {}).get(call_id) is None:
                missing[row["callee"]].append(call_id)
        elif row["kind"] == "reuse" and row["caller"] in records and row["callee"] not in materials.contracts:
            missing[row["caller"]].append(call_id)
    result = {}
    for ident, row in records.items():
        status = row.get("final_status", row.get("status", "pending"))
        review = current_review(row)
        result[ident] = {
            "status": "pending" if status.endswith("_ready") else status,
            "current_review_id": row.get("current_review_id"), "function_coverage": row.get("discovery", {}).get("function_coverage"),
            "unverified_dependencies": list(dict.fromkeys(missing[ident])),
        }
        reason = row.get("final_reason", row.get("reason"))
        if reason and (not review or reason != review.get("reason")):
            result[ident]["reason"] = reason
        elif not review:
            result[ident]["reason"] = "等待函数规约交付。"
    state["functions"] = result
    state["external_materials"] = materials.external()
    state["analysis_translation_failures"] = [row for row in materials.stage1.get("coverage", {}).get(
        "translation_units", []) if row["status"] != "parsed"]
    state["run"]["not_admitted"] = sorted(graph.selected - records.keys())
    incomplete = (state["run"]["not_admitted"] or graph.coverage_gaps or state["analysis_translation_failures"]
                  or any(row["status"] != "approved" or row["unverified_dependencies"] for row in result.values()))
    state["status"] = ("partial" if incomplete else "completed") if state["run"]["phase"] == "done" else "in_progress"


def run(*, stage1_result, output, model_factory, background=(), top_level_spec=(), reuse_contracts=None, resume=False,
        timeout=1800, max_chars=140000, max_revisions=1, model_identity=None, stop_after_functions=None,
        contract_store_root=None, first_draft_seconds=720, workers=3, from_frozen=None):
    if from_frozen is not None and resume:
        raise ValueError("use --from-frozen only when starting a new output directory")
    if (max_revisions < 0 or workers < 1
            or not math.isfinite(timeout) or timeout <= 0 or not math.isfinite(first_draft_seconds)
            or first_draft_seconds <= 0 or (stop_after_functions is not None and stop_after_functions < 1)):
        raise ValueError("invalid stage-two limits")
    source = Path(stage1_result).resolve(strict=True)
    output = Path(output).resolve()
    if output.is_relative_to(source.parent):
        raise ValueError("output must be outside the stage-one directory")
    stage1, stage1_hash = read_stage1(source)
    materials = Materials(source, stage1, output, background, top_level_spec, reuse_contracts)
    store_path = Path(contract_store_root or DEFAULT_CONTRACTS).resolve()
    store = BuiltinContracts(store_path)
    identity = {
        "stage1_sha256": stage1_hash, "materials_sha256": digest(materials.digests),
        "material_paths": digest({key: str(value) for key, value in materials.paths.items()}),
        "reuse_contracts": materials.contracts, "model": model_identity, "contract_store": str(store_path),
        "rules_sha256": digest({path.name: sha256(path) for path in Path(__file__).parent.glob("*.py")}),
        "timeout": timeout, "max_revisions": max_revisions,
        "first_draft_seconds": first_draft_seconds, "stop_after_functions": stop_after_functions, "workers": workers,
    }
    provenance = stage1["provenance"]
    index = provenance.get("value_flow_index")
    if isinstance(index, str) and Path(index).name == index:
        index_path = (source.parent / index).resolve()
        if index_path.is_relative_to(source.parent) and index_path.is_file():
            identity["index_sha256"] = sha256(index_path)
    if not resume:
        output.mkdir(parents=True, exist_ok=True)
    lock = os.open(output, os.O_RDONLY | os.O_DIRECTORY)
    previous_sigterm = None

    def stop(*_):
        raise KeyboardInterrupt()

    try:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError("another stage-two process is writing this run") from exc
        path = output / "stage2.json"
        if resume:
            state, _ = read_checkpoint(path)
            if (state["schema_version"] != RESULT_VERSION or state.get("implementation") != "stage2"
                    or state.get("checkpoint_version") != VERSION or state.get("identity") != identity):
                raise ValueError("checkpoint inputs or rules differ; use a new output directory")
        else:
            if any(output.iterdir()):
                raise ValueError("new output directory must be empty or absent")
            state = {"schema_version": RESULT_VERSION, "checkpoint_version": VERSION, "implementation": "stage2",
                     "stage1_result": str(source), "identity": identity, "formal_call_validation": "not_run",
                     "records": {}, "run": {"phase": "discovery", "events": [], "inflight": []}}
            if from_frozen is not None:
                prior, fingerprint = read_checkpoint(from_frozen)
                old_run = prior["run"]
                if old_run["phase"] == "discovery" or not old_run.get("graph_sha256"):
                    raise ValueError("source checkpoint has no frozen graph")
                for key in ("stage1_sha256", "materials_sha256", "reuse_contracts"):
                    if identity[key] != prior["identity"].get(key):
                        raise ValueError(f"frozen checkpoint differs in {key}")
                if stop_after_functions is not None and len(prior["records"]) > stop_after_functions:
                    raise ValueError("requested limit is smaller than the frozen function set")
                for ident, row in prior["records"].items():
                    if "discovery" not in row:
                        raise ValueError(f"missing discovery for frozen function {ident}")
                    state["records"][ident] = {"discovery": row["discovery"], "spent_seconds": 0, "revisions": 0}
                state["run"].update(phase="writing", graph_sha256=old_run["graph_sha256"],
                                    frozen_source_sha256=fingerprint)
        records, run_state = state["records"], state["run"]
        if resume:
            consulted = {alias for event in run_state["events"] for alias in event.get("consulted_materials", [])}
            consulted.update(ref["path"] for row in records.values() for ref in row.get("material_references", []))
            consulted.update(materials.alias(stage1["graph"]["nodes"][ident]["library"],
                                             stage1["graph"]["nodes"][ident]["source"]["path"])
                             for ident in records)
            for alias in consulted:
                materials.lines(alias)
        if threading.current_thread() is threading.main_thread() and signal.getsignal(signal.SIGTERM) == signal.SIG_DFL:
            previous_sigterm = signal.signal(signal.SIGTERM, stop)
        # An unclean exit cannot distinguish downtime from work. Reuse only committed active time.
        run_state["inflight"] = []
        # An admitted discovery without its result remains eligible after interruption.
        graph = WorkGraph.from_records(stage1, materials, records)
        graph.check_frozen(run_state)
        scheduler = Scheduler(state, graph, max_revisions) if run_state["phase"] != "discovery" else None
        if run_state["phase"] == "paused" and resume:
            scheduler.reactivate()
            run_state["phase"] = run_state.pop("resume_phase", "writing")
        while True:
            project(state, graph, materials)
            save(path, state)
            if run_state["phase"] in {"done", "paused"}:
                return restore_function_views({**state, **graph.fields()})
            if run_state["phase"] == "reflecting":
                from .reverse import reflect
                try:
                    reflect(state, graph, materials, model_factory, timeout=timeout,
                            on_checkpoint=lambda: save(path, state))
                except (OSError, ValueError, RuntimeError, TimeoutError, TimeoutExpired) as exc:
                    reason = "timeout" if isinstance(exc, (TimeoutError, TimeoutExpired)) else getattr(
                        exc, "kind", "model_request_failure")
                    run_state.setdefault("runtime_events", []).append({"kind": "reverse", "error": str(exc),
                                                                       "runtime_reason": reason})
                    counts = run_state.setdefault("runtime_counts", {})
                    counts[reason] = counts.get(reason, 0) + 1
                    run_state.update(phase="paused", stop_reason="runtime_paused", resume_phase="reflecting")
                else:
                    run_state["phase"] = "done"
                continue
            if run_state["phase"] == "discovery":
                jobs = [task("discover", ident) for ident, record in records.items() if "discovery" not in record]
                jobs = [[item] for item in (jobs[:workers] or discovery_jobs(graph, records, stop_after_functions, workers))]
                if not jobs:
                    run_state["phase"] = "writing"
                    run_state["graph_sha256"] = digest([graph.scope, graph.calls])
                    scheduler = Scheduler(state, graph, max_revisions)
                    continue
            else:
                jobs = scheduler.jobs(workers)
                if not jobs:
                    scheduler.stop()
                    continue
            started, active_started = time.time(), time.monotonic()
            arguments = []
            pending = set(range(len(jobs)))
            for job in jobs:
                for item in job:
                    records.setdefault(item["function_id"], {"spent_seconds": 0, "revisions": 0})
                    run_state["inflight"].append({**task_reference(item), "started": started})
                arguments.append((job, graph, records, materials, store, model_factory,
                                  timeout, max_chars, remaining_budget(records, job, first_draft_seconds)))
            project(state, graph, materials)
            save(path, state)

            def settled(index, result):
                # A stop signal can arrive during a role result commit. Finish the atomic checkpoint first.
                previous_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
                try:
                    job = jobs[index]
                    kind = job[0]["kind"]
                    if kind in FIRST and not result.get("partial"):
                        charge_budget(records, job, first_draft_seconds, result["seconds"])
                    if kind == "discover":
                        commit_discovery(records, graph, materials, job[0], result)
                        if result.get("error"):
                            reason = result.get("runtime_reason", "model_request_failure")
                            counts = run_state.setdefault("runtime_counts", {})
                            counts[reason] = counts.get(reason, 0) + 1
                    else:
                        scheduler.settle(job, result)
                    if not result.get("partial"):
                        run_state["events"].append(event(job, result, arguments[index][-1]))
                    task_ids = {item["task_id"] for item in job if not result.get("partial") or
                                item["function_id"] in result.get("values", {})}
                    run_state["inflight"] = [item for item in run_state["inflight"] if item["task_id"] not in task_ids]
                    project(state, graph, materials)
                    save(path, state)
                    if not result.get("partial"):
                        pending.remove(index)
                finally:
                    signal.pthread_sigmask(signal.SIG_SETMASK, previous_mask)

            try:
                execute_batch(arguments, settled)
            except KeyboardInterrupt:
                elapsed = time.monotonic() - active_started
                for index in pending:
                    job = jobs[index]
                    if job[0]["kind"] in FIRST:
                        charge_budget(records, job, first_draft_seconds, elapsed)
                run_state["inflight"] = []
                save(path, state)
                raise
            if run_state["phase"] == "discovery":
                graph = WorkGraph.from_records(stage1, materials, records)
    finally:
        if previous_sigterm is not None:
            signal.signal(signal.SIGTERM, previous_sigterm)
        os.close(lock)
