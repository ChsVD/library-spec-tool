"""Parallelize the final three independent functions of this checkpoint."""
from copy import deepcopy
from functools import partial
import multiprocessing
import signal
import time
import traceback

from stage2.member_batches import member_order
from stage2.pipeline import FIRST_DRAFT_SECONDS, execute_before_review

SIBLINGS = ("ERR_new", "ERR_set_debug", "ERR_set_error")
BODY_PHASES = {"discover", "generate", "review_body"}


def parents(ident, incoming, dependencies):
    return {call["caller"] for call in incoming[ident].values()} | dependencies[ident]


def independent(ids, incoming, dependencies):
    return all(not parents(ident, incoming, dependencies).intersection(ids) for ident in ids)


def admit_siblings(state, scheduler, first):
    """Open the window only at the last three positions of the current workload."""
    records = state["function_records"]
    if first["kind"] != "discover" or len(records) != 8 or scheduler.stop_after_functions != 10:
        return
    scope, nodes, _, outgoing, incoming, dependencies = scheduler.planned(state)
    order = [ident for component in scope["components"]
             for ident in member_order(component["functions"], nodes, outgoing, incoming, dependencies)]
    ids = [first["function_id"], *(ident for ident in order if ident not in records)][:3]
    preceding = set(records) - {ids[0]}
    if (tuple(nodes[ident]["name"] for ident in ids) != SIBLINGS
            or set(order[:7]) != preceding or order[7:10] != ids
            or not independent(set(ids), incoming, dependencies)):
        return
    readiness = [parents(ident, incoming, dependencies) & preceding for ident in ids]
    if len(readiness[0]) != 1 or any(row != readiness[0] for row in readiness[1:]):
        return
    caller, = readiness[0]
    if (nodes[caller]["name"] != "ossl_report_alloc_err_ex"
            or records[caller].get("candidate")
            or not (records[caller].get("body_review") or records[caller].get("failures")
                    or records[caller].get("discovery_error") or records[caller].get("rejected"))):
        return
    for ident in ids[1:]:
        records[ident] = {"revisions": 0}
    scheduler.next_task(state)
    scheduler.export(state)


def choose_batch(state, scheduler):
    pending = list(state["run"]["pending"].values())
    first = pending[0]
    if first["kind"] == "compare_call":
        comparisons = [task for task in pending if task["kind"] == "compare_call"]
        call_ids = {task["call_id"] for task in comparisons}
        audits = scheduler.audits(state, scheduler.active_functions(state), call_ids)
        selected = []
        callers = set()
        for task in comparisons:
            caller = task["function_id"]
            audit = audits[task["call_id"]]
            if caller in callers or call_ids.intersection(audit["prior_calls"]):
                continue
            selected.append(task)
            callers.add(caller)
            if len(selected) == 3:
                break
        return (selected, selected[0]) if selected else ([first], first)

    _, nodes, _, outgoing, incoming, dependencies = scheduler.planned(state)
    if first["kind"] not in BODY_PHASES or nodes[first["function_id"]]["name"] not in SIBLINGS:
        return [first], first
    tasks = [task for task in pending if task["kind"] == first["kind"]
             and nodes[task["function_id"]]["name"] in SIBLINGS]
    ids = {task["function_id"] for task in tasks}
    if len(ids) != len(tasks) or len(tasks) < 2 or not independent(ids, incoming, dependencies):
        return [first], first
    # Only the main process may run a task that could update shared contracts.
    builtin = [task for task in tasks if any(call["detail"].get("kind") == "compiler_builtin"
                                           for call in outgoing[task["function_id"]].values())]
    if len(builtin) > 1:
        return [first], first
    return tasks, builtin[0] if builtin else first


def retry_invalid_report(execute, task, *args):
    for attempt in range(2):
        try:
            return execute(task, *args)
        except ValueError as exc:
            if not str(exc).startswith("invalid model report: "):
                raise
            print(f"{time.strftime('%F %T')} invalid {task['kind']} {task['function_id']} "
                  f"attempt {attempt + 1}: {exc}", flush=True)
            if attempt:
                return {"error": str(exc)}


def run_role(task, state, args):
    try:
        result = execute_before_review(args[0], task, state, *args[1:], lambda: None)
        error = None
    except Exception:
        result = None
        error = traceback.format_exc()
    budget = state["function_records"][task["function_id"]].get("first_draft_budget")
    return result, budget, error


def worker(task, state, args, reader, writer):
    reader.close()
    try:
        writer.send(run_role(task, state, args))
    finally:
        writer.close()


def execute_batch(execute, state, scheduler, factory, guide, timeout, max_chars, save_progress):
    """Dispatch isolated role processes and give validated results back to the one writer."""
    first = next(iter(state["run"]["pending"].values()))
    count = len(state["function_records"])
    admit_siblings(state, scheduler, first)
    if len(state["function_records"]) != count:
        save_progress()
    tasks, main = choose_batch(state, scheduler)
    first = tasks[0]
    execute = partial(retry_invalid_report, execute)
    args = execute, scheduler, factory, guide, timeout, max_chars
    if len(tasks) == 1:
        yield first, execute_before_review(execute, first, state, *args[1:], save_progress)
        return

    _, nodes, calls, _, _, _ = scheduler.planned(state)
    now = time.time()
    for task in tasks:
        record = state["function_records"][task["function_id"]]
        if task["kind"] in {"discover", "generate"} and not record.get("body_review"):
            budget = record.setdefault("first_draft_budget", {"spent_seconds": 0})
            budget.setdefault("started_at", now)
    save_progress()
    if first["kind"] == "compare_call":
        sites = []
        for task in tasks:
            call = calls[task["call_id"]]
            callee = nodes[call["callee"]]["name"] if call.get("callee") else call["detail"].get("name")
            caller = nodes[task["function_id"]]["name"]
            location = call["location"]
            sites.append(f"{caller} -> {callee or 'unresolved'} {location['path']}:{location['line']}")
    else:
        sites = [nodes[task["function_id"]]["name"] for task in tasks]
    print(f"{time.strftime('%F %T')} parallel {first['kind']} " + ", ".join(sites), flush=True)

    def terminate(signum, _frame):
        raise SystemExit(128 + signum)

    handler = signal.signal(signal.SIGTERM, terminate)
    processes = {}
    reports = {}
    completed = False
    try:
        context = multiprocessing.get_context("fork")
        for task in tasks:
            if task is main:
                continue
            receiver, sender = context.Pipe(duplex=False)
            process = context.Process(target=worker, args=(task, state, args, receiver, sender))
            process.start()
            sender.close()
            processes[task["task_id"]] = process, receiver

        # The parent runs the role against a local record, just like the forked workers.
        ident = main["function_id"]
        local = {**state, "function_records": {**state["function_records"],
                                               ident: deepcopy(state["function_records"][ident])}}
        reports[main["task_id"]] = run_role(main, local, args)
        for key, (process, receiver) in processes.items():
            try:
                reports[key] = receiver.recv()
            except EOFError:
                reports[key] = None, None, f"role process {process.pid} exited without a result"
        completed = True
    finally:
        for process, receiver in processes.values():
            if not completed and process.is_alive():
                process.terminate()
            process.join()
            receiver.close()
        signal.signal(signal.SIGTERM, handler)
        errors = []
        for task in tasks:
            result, budget, error = reports.get(task["task_id"], (None, None, None))
            record = state["function_records"][task["function_id"]]
            if budget is not None:
                record["first_draft_budget"] = budget
            elif "started_at" in record.get("first_draft_budget", {}):
                active = record["first_draft_budget"]
                elapsed = max(0, time.time() - active.pop("started_at"))
                active["spent_seconds"] = min(FIRST_DRAFT_SECONDS, active["spent_seconds"] + elapsed)
            if error:
                errors.append(f"{nodes[task['function_id']]['name']} {task['kind']}\n{error}")
        save_progress()

    for task in tasks:
        result, _, _ = reports[task["task_id"]]
        if result is not None:
            yield task, result
    if errors:
        raise RuntimeError("\n".join(errors))
