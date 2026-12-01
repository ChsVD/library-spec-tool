"""Stage two: generate contracts and atomically checkpoint completed tasks."""
import fcntl
import json
import math
import os
import signal
import sys
import threading
import time
from pathlib import Path
from .storage import save
from .contract_store import ContractStore, DEFAULT_ROOT
from .contract_tools import ContractLog, ContractTools, DECISION_GUIDE, WRITE_GUIDE

from stage1.inputs import sha256
from .exchange import TOOLS
from .materials import Materials
from .schedule import digest

GUIDE = Path(__file__).resolve().parents[1] / "SPECIFICATION_WRITING_GUIDE.md"


FIRST_DRAFT_SECONDS = 15 * 60


class DraftDeadline(Exception):
    """The shared discovery and writing budget has expired."""


def execute_before_review(execute, task, state, scheduler, factory, guide, timeout, max_chars, save_progress):
    record = state["function_records"][task["function_id"]]
    if task["kind"] not in ("discover", "generate") or record.get("body_review"):
        return execute(task, state, scheduler, factory, guide, timeout, max_chars)

    budget = record.setdefault("first_draft_budget", {"spent_seconds": 0})
    # On an unclean exit the dispatch timestamp survives. A handled interruption
    # saves actual processing time and excludes the pause before resume.
    now = time.time()
    if "started_at" in budget:
        budget["spent_seconds"] += max(0, now - budget.pop("started_at"))
    remaining = FIRST_DRAFT_SECONDS - budget["spent_seconds"]
    started = time.monotonic()
    budget["started_at"] = now
    phase = "首次补边" if task["kind"] == "discover" else "准备或校验初稿"
    detail = budget.get("last_activity", phase)

    def expired(*_):
        raise DraftDeadline()

    def timed_factory(role, ident):
        model = factory(role, ident)

        def request(messages, *, timeout):
            nonlocal detail
            detail = phase + "，等待模型回复"
            if len(messages) >= 4:
                try:
                    previous = json.loads(messages[-2]["content"])
                    detail += "，上一步 " + str({k: v for k, v in previous.items() if k != "report"})[:300]
                    feedback = json.loads(messages[-1]["content"])
                    if isinstance(feedback, dict) and feedback.get("error"):
                        detail += "，校验反馈 " + str(feedback["error"])[:200]
                except (ValueError, TypeError):
                    pass
            budget["last_activity"] = detail
            left = remaining - (time.monotonic() - started)
            if left <= 0:
                expired()
            return model(messages, timeout=min(timeout, left))
        return request

    timer = threading.current_thread() is threading.main_thread() and not signal.getitimer(signal.ITIMER_REAL)[0]
    handler = None
    term_handler = None
    interrupted = False

    def terminate(signum, _frame):
        raise SystemExit(128 + signum)

    try:
        if timer and signal.getsignal(signal.SIGTERM) == signal.SIG_DFL:
            term_handler = signal.signal(signal.SIGTERM, terminate)
        save_progress()
        left = remaining - (time.monotonic() - started)
        if left <= 0:
            expired()
        if timer:
            handler = signal.signal(signal.SIGALRM, expired)
            signal.setitimer(signal.ITIMER_REAL, left)
        result = execute(task, state, scheduler, timed_factory, guide, timeout, max_chars)
        if time.monotonic() - started >= remaining:
            expired()
        return result
    except (KeyboardInterrupt, SystemExit):
        interrupted = True
        raise
    except Exception as exc:
        if isinstance(exc, DraftDeadline) or time.monotonic() - started >= remaining:
            reason = f"未能在 {FIRST_DRAFT_SECONDS // 60} 分钟内交给正文审核。所在环节：{phase}。最后活动：{detail}。"
            return {"error": reason, "first_draft_expired": True}
        interrupted = True
        raise
    finally:
        if handler is not None:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, handler)
        if term_handler is not None:
            signal.signal(signal.SIGTERM, term_handler)
        budget.pop("started_at", None)
        budget["spent_seconds"] = min(FIRST_DRAFT_SECONDS, budget["spent_seconds"] + time.monotonic() - started)
        if interrupted:
            save_progress()


def run(*, stage1_result, output, model_factory, background=(), top_level_spec=(), reuse_contracts=None, resume=False, import_checkpoint=None,
        timeout=600, max_chars=100_000, max_revisions=1, model_identity=None,
        member_batch_size=None, stop_after_functions=None, contract_store_root=DEFAULT_ROOT,
        execute_batch=None):
    """Run the isolated stage-two roles with a resumable, stage-three compatible handoff."""
    from . import fm_roles
    from .edge_discovery import PROMPT as EDGE_PROMPT
    from .edge_trace import index_source
    from .exchange import BODY_REVIEWER, BODY_TOOLS, CALL_REVIEWER, REQUIREMENT_WRITER, SCOPED_REVIEWER, SCOPED_WRITER
    from .incremental_roles import execute
    from .incremental_schedule import CHECKPOINT_VERSION, RULES_VERSION, IncrementalSchedule, new_checkpoint

    if not math.isfinite(timeout) or timeout <= 0 or max_chars < 30_000 or max_revisions < 0:
        raise ValueError("expected positive timeout, at least 30000 context characters, and nonnegative revisions")
    if (member_batch_size is not None and member_batch_size < 1
            or stop_after_functions is not None and stop_after_functions < 1):
        raise ValueError("member batch size and function limit must be positive")
    stage1_path = Path(stage1_result).resolve(strict=True)
    stage1 = json.loads(stage1_path.read_text(encoding="utf-8"))
    if stage1.get("schema_version") != 1 or stage1.get("status") not in ("analysis_completed", "partial_analysis"):
        raise ValueError("expected a completed or partial stage-one result with schema_version 1")
    output = Path(output).resolve()
    if output.is_relative_to(stage1_path.parent):
        raise ValueError("output must be outside the stage-one run")
    materials = Materials(stage1_path, stage1, background, reuse_contracts, output, top_level_spec=top_level_spec)
    materials.stage1 = stage1
    materials.configuration = stage1["configuration"]
    guide = GUIDE.read_text(encoding="utf-8")
    index_name, _ = index_source(stage1["provenance"])
    index_digest = None
    if isinstance(index_name, str) and Path(index_name).name == index_name:
        try:
            index_path = (stage1_path.parent / index_name).resolve(strict=True)
            if index_path.is_relative_to(stage1_path.parent) and index_path.is_file():
                index_digest = sha256(index_path)
        except (OSError, ValueError):
            pass
    identity = {
        "stage1_sha256": sha256(stage1_path), "writing_guide_sha256": sha256(GUIDE),
        "graph_index_sha256": index_digest,
        "materials_sha256": digest(materials.digests), "reuse_contracts": materials.contracts,
        "top_level_spec": [{"path": str(materials.paths[alias]), "sha256": materials.digests[alias]}
                           for alias in materials.top_level_spec],
        "prompt_sha256": digest([fm_roles.AGENT_GUIDE, fm_roles.WRITER, fm_roles.BODY, fm_roles.CALL, fm_roles.COMBINED, EDGE_PROMPT, SCOPED_WRITER, SCOPED_REVIEWER, BODY_REVIEWER, BODY_TOOLS, CALL_REVIEWER, REQUIREMENT_WRITER, TOOLS,
                                 WRITE_GUIDE, DECISION_GUIDE]),
        "model": model_identity, "max_chars": max_chars, "max_revisions": max_revisions,
        "contract_store": str(Path(contract_store_root).resolve()),
    }
    if resume and import_checkpoint:
        raise ValueError("import and resume are mutually exclusive")
    if not resume:
        output.mkdir(parents=True, exist_ok=False)
    handle = os.open(output, os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError("another stage-two process is writing this run") from exc
        path = output / "stage2.json"
        if resume:
            state = json.loads(path.read_text(encoding="utf-8"))
            if (state.get("checkpoint_version") != CHECKPOINT_VERSION
                    or state.get("run", {}).get("rules_version") != RULES_VERSION
                    or state.get("identity") != identity):
                raise ValueError("checkpoint format, inputs or rules are incompatible; use a new run directory")
            state["stage1_result"] = str(stage1_path)
        else:
            state = new_checkpoint(stage1_path, identity)
            if import_checkpoint:
                from copy import deepcopy
                old = json.loads(Path(import_checkpoint).read_text(encoding="utf-8"))
                required = ("stage1_sha256", "materials_sha256", "reuse_contracts", "top_level_spec", "contract_store")
                if old.get("checkpoint_version") != 2 or any(old.get("identity", {}).get(k) != identity[k] for k in required):
                    raise ValueError("old checkpoint source/configuration/materials differ")
                state["function_records"] = deepcopy(old["function_records"])
                state["call_records"] = deepcopy(old["call_records"])
                state["run"]["overlay"] = deepcopy(old["run"]["overlay"])
                state["run"]["imported_from"] = str(Path(import_checkpoint).resolve())
                for record in state["function_records"].values():
                    record.pop("first_draft_budget", None)
                    record.pop("candidate", None)
                    record.pop("discovery_error", None)
                    record.pop("failures", None)
                # Discovery is rerun under the new rules. Existing reviews remain version checked.

        store = ContractStore(Path(identity["contract_store"]))
        materials.contract_log = ContractLog(output, store)
        state["contract_store"] = str(store.root)
        state["contract_changes"] = materials.contract_log.path.name
        scheduler = IncrementalSchedule(stage1, materials, audit_calls, max_revisions=max_revisions,
                                         stop_after_functions=stop_after_functions)
        scheduler.next_task(state)
        scheduler.export(state)
        save(path, state)
        while state["run"]["pending"]:
            def save_progress():
                save(path, state)

            if execute_batch is None:
                task = next(iter(state["run"]["pending"].values()))
                result = execute_before_review(execute, task, state, scheduler, model_factory, guide, timeout,
                                               max_chars, save_progress)
                results = [(task, result)]
            else:
                results = execute_batch(execute, state, scheduler, model_factory, guide, timeout,
                                        max_chars, save_progress)
            for task, result in results:
                updated = scheduler.commit_result(state, task, result)
                if updated is state:
                    # A shared interface can change while a model exchange is in flight.
                    scheduler.next_task(state)
                    scheduler.export(state)
                    save_progress()
                    continue
                save(path, updated)
                if result.get("first_draft_expired"):
                    node = stage1["graph"]["nodes"][task["function_id"]]
                    print(f"{node['name']}: {result['error']}", file=sys.stderr, flush=True)
                state = updated
        return state
    finally:
        os.close(handle)


def audit_calls(calls, records, outgoing, nodes, materials):
    """Build read-only caller, callee and preceding-provider context."""
    store = materials.contract_log.store
    drafts = {ident: record["draft"] for ident, record in records.items()}
    requirements = {row["call_id"]: row for draft in drafts.values() for row in draft["call_requirements"]}
    material_reader = materials.reader()
    providers = {}

    def provider(call, key):
        if key in providers:
            return providers[key]
        target = call["callee"]
        draft = drafts.get(target, {})
        result = {"call": call, "cases": draft.get("cases", []),
                  "semantics": {field: draft.get(field) for field in ("symbols", "assumptions", "uncovered")},
                  "body_review": records.get(target, {}).get("body_review"),
                  "requirement": requirements.get(key)}
        if call["kind"] == "reuse" and target in materials.contracts:
            ref = materials.contracts[target]
            lines, _ = material_reader.lines(ref["path"])
            result["interface_clauses"] = ["\n".join(lines[ref["start"] - 1:ref["end"]])]
            result["interface_version"] = {**ref, "digest": materials.digests[ref["path"]]}
        if call.get("detail", {}).get("kind") == "compiler_builtin":
            builtin = ContractTools({"outgoing": {key: call}}, nodes, materials).calls[key]
            hit = store.lookup(builtin["name"], builtin["profile"])
            result["interface_version"] = {field: value for field, value in hit.items() if field != "spec"}
            result["interface_version"].update(operation=builtin["name"], profile=builtin["profile"])
            if hit["status"] == "matched":
                operation = hit["spec"]["operations"][builtin["name"]]
                result["interface_clauses"] = [operation["ensures"]]
        providers[key] = result
        return result

    def potentially_prior(previous, current):
        before, here = previous["location"], current["location"]
        if before.get("path") != here.get("path") or not before.get("line") or not here.get("line"):
            return False
        return (before["line"], before.get("column") or 0) < (here["line"], here.get("column") or 0)

    audit = {}
    for key, call in calls.items():
        caller, callee = call["caller"], call["callee"]
        callee_context = provider(call, key)
        requirement = requirements.get(key)
        complete = requirement is not None and (
            (call["kind"] == "internal" and callee in drafts)
            or (call["kind"] == "reuse" and callee in materials.contracts)
            or callee_context.get("interface_version", {}).get("status") == "matched")
        prior = {prior_key: provider(prior_call, prior_key)
                 for prior_key, prior_call in outgoing[caller].items() if potentially_prior(prior_call, call)}
        caller_draft = drafts.get(caller, {})
        audit[key] = {"call": call, "requirement": requirement, "incomplete": not complete,
                      "callee_cases": callee_context["cases"], "callee_semantics": callee_context["semantics"],
                      "callee_body_review": callee_context["body_review"], "prior_calls": prior,
                      "interface_version": callee_context.get("interface_version"),
                      "interface_clauses": callee_context.get("interface_clauses", []),
                      "caller_cases": caller_draft.get("cases", []),
                      "caller_symbols": caller_draft.get("symbols"),
                      "caller_assumptions": caller_draft.get("assumptions", []),
                      "caller_body_review": records.get(caller, {}).get("body_review")}
    return audit
