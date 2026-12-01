"""Complete and freeze discovery, then dispatch top-down local spec work."""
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

from . import discovery, roles
from .builtins import BuiltinContracts
from .graph import WorkGraph
from .inputs import Materials, digest

VERSION = 1
DEFAULT_CONTRACTS = Path(__file__).resolve().parents[1] / "stage2" / "contracts"
FIRST = {"discover", "write"}


class Deadline(Exception):
    pass


def save(path, state):
    temporary = None
    try:
        with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as stream:
            temporary = Path(stream.name)
            json.dump(state, stream, ensure_ascii=False, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def perform(task, graph, records, materials, store, factory, timeout, max_chars, allowance):
    started = time.monotonic()
    kind, ident = task["kind"], task["function_id"]
    limited = kind in FIRST and allowance <= timeout
    allotted = min(allowance, timeout) if kind in FIRST else timeout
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
            return model(messages, timeout=min(timeout, remaining))

        return call

    result, previous = {}, None
    try:
        if allotted <= 0:
            expire()
        if timer:
            previous = signal.signal(signal.SIGALRM, expire)
            signal.setitimer(signal.ITIMER_REAL, allotted)
        if kind == "discover":
            scoped = {**task, "outgoing": graph.outgoing[ident]}
            value = discovery.discover(scoped, graph.nodes, materials, timed_factory, "", allotted, max_chars,
                                       on_action=on_action)
            result = {"value": value, "telemetry": value.get("telemetry", [])}
        else:
            builtin = records[ident].get("builtin")
            if builtin is None:
                builtin = store.collect(graph.outgoing[ident], graph.nodes, materials.stage1["provenance"],
                                        materials.compile_args, materials.alias, ambiguous=materials.ambiguous)
            result = roles.execute(task, graph, records, materials, builtin, timed_factory, timeout=allotted,
                                   max_chars=max_chars, on_action=on_action)
            result["builtin"] = builtin
        if time.monotonic() - started >= allotted:
            expire()
    except (OSError, ValueError, RuntimeError, TimeoutError, TimeoutExpired, Deadline) as exc:
        expired = isinstance(exc, Deadline) or time.monotonic() - started >= allotted
        result = {"error": (f"首次补边和写作累计达到限时。最后活动 {activity}。" if expired and limited
                            else f"任务会话超时。最后活动 {activity}。" if expired else str(exc)),
                  "first_draft_expired": expired and limited}
    finally:
        if previous is not None:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous)
    return {**result, "seconds": time.monotonic() - started, "activity": activity}


def worker(connection, args):
    try:
        connection.send(perform(*args))
    except (KeyError, TypeError, AttributeError) as exc:
        connection.send({"internal_error": f"{type(exc).__name__}: {exc}"})
    finally:
        connection.close()


def execute_batch(args, settled):
    if len(args) == 1:
        settled(0, perform(*args[0]))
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
                    result = {"error": "角色进程未交付结果。", "seconds": time.monotonic() - started}
                pending.remove(receive)
                if "internal_error" in result:
                    raise RuntimeError(f"stage-two worker failed: {result['internal_error']}")
                settled(index, result)
            for receive in list(pending):
                index, process, started = children[receive]
                task, *_, timeout, _, allowance = args[index]
                limit = min(allowance, timeout) if task["kind"] in FIRST else timeout
                elapsed = time.monotonic() - started
                if elapsed >= limit + 2:
                    process.kill()
                    result = {"error": "角色进程超时。最后活动为等待角色结果。",
                              "seconds": limit, "first_draft_expired": task["kind"] in FIRST and allowance <= timeout}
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


def task(kind, ident, group=()):
    result = {"kind": kind, "function_id": ident, "component_members": list(group)}
    return {**result, "task_id": digest(result)[:24]}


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


def write_jobs(graph, records, workers):
    ready = set(key for key, group in graph.groups.items()
                if all(records[ident].get("write_finished")
                       for ident in group if ident in records))
    jobs = []
    for key, group in graph.groups.items():
        members = [ident for ident in group if ident in records]
        if key not in ready and graph.parents[key] <= ready:
            jobs.extend(task("write", ident, group) for ident in members if not records[ident].get("write_finished"))
        elif key in ready:
            for ident in members:
                row = records[ident]
                if row.get("status") == "review_ready":
                    jobs.append(task("review", ident, group))
                elif row.get("status") == "revise_ready":
                    jobs.append(task("revise", ident, group))
        if len(jobs) >= workers:
            break
    return jobs[:workers]


def commit(state, graph, materials, task, result, budget, max_revisions):
    ident, kind = task["function_id"], task["kind"]
    row = state["records"][ident]
    if kind in FIRST:
        row["spent_seconds"] = min(budget, row["spent_seconds"] + result["seconds"])
    error, value = result.get("error"), result.get("value")
    if kind == "discover":
        if error:
            value = {"proposals": [], "sites": {}, "gaps": [{"kind": "discovery_failed", "reason": error}],
                     "function_coverage": {"status": "unverified", "reason": error}}
        proposals = value.get("proposals", [])
        if any(not graph.proposal(ident, item, materials) for item in proposals):
            value = {**value, "proposals": [],
                     "gaps": [*value.get("gaps", []), {"kind": "rejected_edges", "reason": "invalid discovery evidence"}],
                     "function_coverage": {"status": "unverified", "reason": "invalid discovery evidence"}}
        row["discovery"] = value
    if kind == "write" or (kind == "discover" and result.get("first_draft_expired")):
        row["write_finished"] = True
    if error:
        if kind != "discover" or result.get("first_draft_expired"):
            row.update(status="pending", reason=error)
        if result.get("first_draft_expired"):
            row["spent_seconds"] = budget
            row["first_draft_expired"] = True
    elif kind == "write":
        row.update(draft=value, builtin=result["builtin"], candidate=value["spec"], status="review_ready")
    elif kind == "revise":
        row["revisions"] += 1
        if "cannot_revise" in value:
            row.update(status="conditional", reason=value["cannot_revise"])
        elif value["spec"] == row["candidate"]:
            row.update(status="conditional", reason="修订未改变候选。 " + row["review"]["reason"])
        else:
            row["candidate"] = value["spec"]
            row["status"] = "review_ready"
    elif kind == "review":
        row["review"] = value
        row["reason"] = value["reason"]
        if value["status"] == "revise":
            row.setdefault("rejected", []).append({"spec": row["candidate"], "review": value})
            row["status"] = "revise_ready" if row["revisions"] < max_revisions else "conditional"
        else:
            row["status"] = value["status"]
    state["run"]["events"].append({"task": task, **{key: result[key] for key in (
        "seconds", "activity", "telemetry", "inputs_sha256", "consulted_materials", "error", "first_draft_expired") if key in result}})


def project(state, graph, materials):
    state.update(scope=graph.scope, calls=graph.calls, analysis_gaps=graph.coverage_gaps)
    state["accepted_edges"] = graph.accepted_edges
    state["run"]["material_warnings"] = graph.material_warnings
    records = state["records"]
    missing = defaultdict(list)
    for row in graph.coverage_gaps:
        missing[row["caller"]].append(row.get("gap_id") or "gap-" + digest(row)[:24])
    for call_id, row in graph.calls.items():
        if row["kind"] == "internal" and row["caller"] in records and row["callee"] in records:
            if "draft" not in records[row["caller"]]:
                missing[row["callee"]].append(call_id)
        elif row["kind"] == "reuse" and row["caller"] in records and row["callee"] not in materials.contracts:
            missing[row["caller"]].append(call_id)
    result = {}
    for ident, row in records.items():
        current = row.get("candidate")
        spec = None
        if current:
            spec = {"purpose": current["post_condition"], "symbols": current["signature"],
                    "cases": [{"name": "default", "with": current["signature"], "require": current["pre_condition"],
                               "ensure": current["post_condition"]}], "assumptions": [], "uncovered": [],
                    "evidence": row["draft"]["evidence"], "common_needs": row["draft"]["common_needs"],
                    "call_requirements": [{"call_id": call_id,
                                           **{k: supply[k] for k in ("condition", "available", "needed")}}
                                          for supply in row["draft"]["supplies"] for call_id in supply["call_ids"]]}
        status = row.get("status", "pending")
        result[ident] = {
            "status": "pending" if status.endswith("_ready") else status,
            "reason": row.get("reason", "等待函数规约交付。"), "draft": spec, "spec": current,
            "supplies": row.get("draft", {}).get("supplies", []),
            "body_review": row.get("review"), "function_coverage": row.get("discovery", {}).get("function_coverage"),
            "unverified_dependencies": list(dict.fromkeys(missing[ident])),
        }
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
        contract_store_root=None, first_draft_seconds=720, workers=3):
    if (max_chars < 10000 or max_revisions < 0 or workers < 1
            or not math.isfinite(timeout) or timeout <= 0 or not math.isfinite(first_draft_seconds)
            or first_draft_seconds <= 0 or (stop_after_functions is not None and stop_after_functions < 1)):
        raise ValueError("invalid stage-two limits")
    source = Path(stage1_result).resolve(strict=True)
    output = Path(output).resolve()
    if output.is_relative_to(source.parent):
        raise ValueError("output must be outside the stage-one directory")
    stage1 = json.loads(source.read_text(encoding="utf-8"))
    if stage1.get("schema_version") != 1 or stage1.get("status") not in ("analysis_completed", "partial_analysis"):
        raise ValueError("expected a completed stage-one result")
    materials = Materials(source, stage1, output, background, top_level_spec, reuse_contracts)
    store_path = Path(contract_store_root or DEFAULT_CONTRACTS).resolve()
    store = BuiltinContracts(store_path)
    identity = {
        "stage1_sha256": sha256(source), "materials_sha256": digest(materials.digests),
        "material_paths": digest({key: str(value) for key, value in materials.paths.items()}),
        "reuse_contracts": materials.contracts, "model": model_identity, "contract_store": str(store_path),
        "rules_sha256": digest({path.name: sha256(path) for path in Path(__file__).parent.glob("*.py")}),
        "timeout": timeout, "max_chars": max_chars, "max_revisions": max_revisions,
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
            state = json.loads(path.read_text(encoding="utf-8"))
            if state.get("implementation") != "stage2_next" or state.get("checkpoint_version") != VERSION or state.get(
                    "identity") != identity:
                raise ValueError("checkpoint inputs or rules differ; use a new output directory")
        else:
            if any(output.iterdir()):
                raise ValueError("new output directory must be empty or absent")
            state = {"schema_version": 1, "checkpoint_version": VERSION, "implementation": "stage2_next",
                     "stage1_result": str(source), "identity": identity, "formal_call_validation": "not_run",
                     "records": {}, "run": {"phase": "discovery", "events": [], "inflight": []}}
        records, run_state = state["records"], state["run"]
        if resume:
            consulted = {alias for event in run_state["events"] for alias in event.get("consulted_materials", [])}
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
        discovered = {ident: row["discovery"] for ident, row in records.items() if "discovery" in row}
        graph = WorkGraph(stage1, materials, discovered)
        if run_state["phase"] != "discovery" and run_state["graph_sha256"] != digest([graph.scope, graph.calls]):
            raise ValueError("frozen work graph differs from the checkpoint")
        while True:
            project(state, graph, materials)
            save(path, state)
            if run_state["phase"] == "done":
                return state
            if run_state["phase"] == "discovery":
                jobs = [task("discover", ident) for ident, record in records.items() if "discovery" not in record]
                jobs = jobs[:workers] or discovery_jobs(graph, records, stop_after_functions, workers)
                if not jobs:
                    run_state["phase"] = "writing"
                    run_state["graph_sha256"] = digest([graph.scope, graph.calls])
                    continue
            else:
                jobs = write_jobs(graph, records, workers)
                if not jobs:
                    run_state.update(phase="done", stop_reason="function_limit" if run_state["not_admitted"] else "queue_empty")
                    continue
            started, active_started = time.time(), time.monotonic()
            arguments = []
            for item in jobs:
                record = records.setdefault(item["function_id"], {"spent_seconds": 0, "revisions": 0})
                run_state["inflight"].append({**item, "started": started})
                arguments.append((item, graph, records, materials, store, model_factory,
                                  timeout, max_chars, first_draft_seconds - record["spent_seconds"]))
            save(path, state)
            def settled(index, result):
                item = jobs[index]
                commit(state, graph, materials, item, result, first_draft_seconds, max_revisions)
                run_state["inflight"] = [active for active in run_state["inflight"]
                                         if active["task_id"] != item["task_id"]]
                save(path, state)

            try:
                execute_batch(arguments, settled)
            except KeyboardInterrupt:
                elapsed = time.monotonic() - active_started
                for item in run_state["inflight"]:
                    if item["kind"] in FIRST:
                        record = records[item["function_id"]]
                        record["spent_seconds"] = min(first_draft_seconds, record["spent_seconds"] + elapsed)
                run_state["inflight"] = []
                save(path, state)
                raise
            if run_state["phase"] == "discovery":
                graph = WorkGraph(stage1, materials, {ident: row["discovery"] for ident, row in records.items()
                                                      if "discovery" in row})
    finally:
        if previous_sigterm is not None:
            signal.signal(signal.SIGTERM, previous_sigterm)
        os.close(lock)
