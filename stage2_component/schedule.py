"""Durable, component-level forward work on a frozen condensation graph.

One queue item owns an entire SCC. Only cross-component questions create
continuations; a writer's candidate is checkpointed before its reviewer starts.
"""
from copy import deepcopy
import time

from stage2.inputs import digest

from . import roles


TAGS = {"initial", "own_spec", "callee_question", "upstream_change"}
FIELDS = ("condition", "available", "needed")


def supplies(row):
    """Expand grouped call sites so a regrouping alone never counts as a change."""
    return {key: {field: item[field] for field in FIELDS}
            for item in row.get("supplies", [])
            for key in item.get("call_ids", [item.get("call_id")]) if key is not None}


def draft_version(row):
    return digest({"specs": row.get("specs", {}), "supplies": row.get("supplies", [])})


class Scheduler:
    def __init__(self, state, graph, max_revisions):
        self.state, self.graph = state, graph
        self.records, self.run = state["components"], state["run"]
        self.tasks = self.run.setdefault("group_tasks", [])
        self.feedback = self.run.setdefault("feedback", [])
        self.max_revisions = max_revisions
        self.groups = {ident: cid for cid, row in self.records.items() for ident in row["members"]}

    def incoming(self, cid):
        terms, versions = {}, {}
        for key, call in self.graph.calls.items():
            source, target = self.groups.get(call["caller"]), self.groups.get(call.get("callee"))
            if target != cid or source is None or source == cid:
                continue
            row = self.records[source]
            version = row.get("published_supplies", {}).get(key)
            versions[key] = version
            terms[key] = row.get("supply_versions", {}).get(version)
        return terms, versions

    def active(self, cid):
        return next((task for task in reversed(self.tasks)
                     if task["component_id"] == cid and task["step"] != "done"), None)

    def new(self, cid, tag, feedback=()):
        assert tag in TAGS
        task = {"id": f"group-task-{len(self.tasks) + 1}", "component_id": cid,
                "tag": tag, "step": "write", "feedback": list(feedback), "returns": [],
                "attempts": {}, "awaiting": []}
        self.tasks.append(task)
        return task

    def initials(self):
        for cid in self.records:
            row = self.records[cid]
            parents = set(self.graph.parents[cid]) & self.records.keys()
            if (not row.get("initial_settled") and not self.active(cid)
                    and all(self.records[parent].get("initial_settled") for parent in parents)):
                self.new(cid, "initial")

    def next(self):
        self.initials()
        ready = [task for task in self.tasks if task["step"] in {"write", "review"}]
        return min(ready, key=lambda task: (task["tag"] == "initial", task["step"] != "review",
                                           self.tasks.index(task)), default=None)

    def task_input(self, task):
        cid = task["component_id"]
        terms, versions = self.incoming(cid)
        if task["step"] == "write":
            task["incoming_versions"] = versions
        return {"kind": task["step"], "component_id": cid,
                "members": list(self.records[cid]["members"]), "tag": task["tag"],
                "task_id": digest([task["id"], task["step"], task["tag"],
                                   task.get("attempts"), task.get("staged", {}).get("draft_version")])[:24],
                "feedback": deepcopy(task["feedback"]), "incoming_supplies": terms,
                "incoming_versions": deepcopy(task["incoming_versions"]),
                "previous_supplies": deepcopy(task.get("previous_supplies", {})),
                "supply_changes": deepcopy(task.get("supply_changes", {}))}

    def stale(self, task):
        return task.get("incoming_versions") != self.incoming(task["component_id"])[1]

    def refresh(self, task):
        task.update(step="write", tag="upstream_change")
        task.pop("staged", None)
        task["feedback"].append({"kind": "upstream_change", "reason": "上层供需已更新，重新核对当前稿。"})

    def pause(self, task, reason, runtime_reason="revision_limit"):
        task.update(step="paused", stop_reason=reason)
        row = self.records[task["component_id"]]
        row.update(status="incomplete", reason=reason)
        self.run.setdefault("events", []).append({"component_id": task["component_id"], "kind": "pause",
            "tag": task["tag"], "elapsed": 0, "rounds": 0, "reads": 0,
            "runtime_reason": runtime_reason, "error": reason})

    def merge(self, task, result):
        row = self.records[task["component_id"]]
        value = result["value"]
        if "cannot_revise" in value:
            self.pause(task, value["cannot_revise"], "cannot_revise")
            return
        previous = supplies(row)
        row.setdefault("specs", {}).update(deepcopy(value.get("specs", {})))
        merged = {**previous, **supplies(value)}
        row["supplies"] = [{"call_id": key, **terms} for key, terms in sorted(merged.items())]
        for field in ("evidence", "common_needs"):
            if field in value:
                row[field] = deepcopy(value[field])
        for field in ("material_references", "compilation_contexts", "material_packet"):
            if field in result:
                row[field] = deepcopy(result[field])
        row["draft_version"] = draft_version(row)
        row["status"] = "review_ready"
        task["previous_supplies"] = previous
        task["answers"] = deepcopy(value.get("answers", {}))
        task["staged"] = {"draft_version": row["draft_version"]}
        task["step"] = "review"
        row["write_finished"] = True

    def publish(self, cid):
        row = self.records[cid]
        previous = row.get("published_supplies", {})
        versions = {key: digest(terms) for key, terms in supplies(row).items()}
        history = row.setdefault("supply_versions", {})
        history.update({digest(terms): terms for terms in supplies(row).values()})
        row["published_supplies"] = versions
        return {key: {"before": previous.get(key), "after": versions.get(key)}
                for key in previous.keys() | versions.keys() if previous.get(key) != versions.get(key)}

    def notify(self, cid, changes, returned):
        targets = {}
        for key, change in changes.items():
            call = self.graph.calls[key]
            target = self.groups.get(call.get("callee"))
            if target and target != cid and target not in returned:
                targets.setdefault(target, {})[key] = change
        for target, affected in targets.items():
            row = self.records[target]
            if not row.get("write_finished"):
                continue
            active = self.active(target)
            used = active.get("incoming_versions", {}) if active else row.get("review_incoming_versions", {})
            affected = {key: change for key, change in affected.items() if used.get(key) != change["after"]}
            if not affected:
                continue
            feedback = {"kind": "upstream_change", "source_component_id": cid,
                        "target_component_id": target, "call_ids": sorted(affected), "supply_changes": affected}
            if active:
                active["feedback"].append(feedback)
                if active["step"] != "waiting":
                    self.refresh(active)
            else:
                self.new(target, "upstream_change", [feedback])

    def finish(self, task, status, reason=None, *, review=None):
        cid, row = task["component_id"], self.records[task["component_id"]]
        row.update(status=status, initial_settled=True)
        if reason:
            row["reason"] = reason
        else:
            row.pop("reason", None)
        if review is None:
            review = {"component_id": cid, "tag": task["tag"], "status": status, "reason": reason or ""}
        row["review"] = deepcopy(review)
        task["step"] = "done"
        task.pop("staged", None)
        task.pop("previous_supplies", None)
        changes = self.publish(cid) if status in {"approved", "conditional"} else {}
        task["supply_changes"] = changes
        returned = set()
        for feedback_id in task["returns"]:
            link = next(item for item in self.feedback if item["feedback_id"] == feedback_id)
            waiting = next(item for item in self.tasks if item["id"] == link["origin_task"])
            answer = task.get("answers", {}).get(feedback_id)
            related = {key: change for key, change in changes.items() if key in link["call_ids"]}
            link.update(status="returned", answer=answer, supply_changes=related, outcome=status)
            waiting["awaiting"] = [key for key in waiting["awaiting"] if key != feedback_id]
            waiting["feedback"].append(deepcopy(link))
            returned.add(waiting["component_id"])
            if not waiting["awaiting"]:
                if status in {"approved", "conditional"} and (answer or related):
                    waiting.update(step="write", tag="upstream_change")
                else:
                    self.finish(waiting, "conditional", "上层尚未提供解决原问题的新事实。")
        self.notify(cid, changes, returned)

    def questions(self, task, review):
        cid = task["component_id"]
        items = [*review.get("questions", []), *review.get("feedback", [])]
        linked = []
        for item in items:
            if item.get("kind") != "upstream" and "question" not in item:
                continue
            target = item.get("target_component_id")
            keys = item.get("call_ids", [item.get("call_id")])
            if (target not in self.records or target == cid or not keys
                    or any(self.groups.get(self.graph.calls.get(key, {}).get("caller")) != target
                           or self.groups.get(self.graph.calls.get(key, {}).get("callee")) != cid for key in keys)):
                continue
            fingerprint = digest([cid, target, sorted(keys), item.get("question", review.get("reason")),
                                  {key: task["incoming_versions"].get(key) for key in keys}])[:24]
            if any(entry["feedback_id"] == fingerprint for entry in [*self.feedback, *linked]):
                continue
            linked.append({**deepcopy(item), "kind": "callee_question", "feedback_id": fingerprint,
                           "source_component_id": cid, "target_component_id": target,
                           "origin_task": task["id"], "call_ids": sorted(keys), "status": "waiting",
                           "reason": review.get("reason", "")})
        if not linked:
            return False
        task["step"] = "waiting"
        self.records[cid].update(status="conditional", initial_settled=True)
        for link in linked:
            self.feedback.append(link)
            task["awaiting"].append(link["feedback_id"])
            target = link["target_component_id"]
            authority = self.active(target)
            if authority is None:
                authority = self.new(target, "callee_question", [deepcopy(link)])
            else:
                authority["feedback"].append(deepcopy(link))
                if authority["step"] != "paused":
                    authority.update(step="write", tag="callee_question")
                    authority.pop("staged", None)
            authority["returns"].append(link["feedback_id"])
        return True

    def review(self, task, result, submitted):
        cid, row = task["component_id"], self.records[task["component_id"]]
        review = result["value"]
        material_id = digest(row.get("material_references", []))
        self.state.setdefault("material_sets", {})[material_id] = deepcopy(row.get("material_references", []))
        history = {"task_id": submitted["task_id"], "tag": task["tag"], "review": deepcopy(review),
                   "draft_version": task["staged"]["draft_version"],
                   "incoming_versions": deepcopy(task["incoming_versions"]),
                   "material_references_ref": material_id}
        row.setdefault("reviews", []).append(history)
        if self.stale(task):
            history["stale"] = True
            self.refresh(task)
            return
        row["review"] = deepcopy(review)
        row["review_incoming_versions"] = deepcopy(task["incoming_versions"])
        if review["status"] in {"revise", "conditional"} and self.questions(task, review):
            return
        if review["status"] == "revise":
            task["feedback"].append(deepcopy(review))
            task["tag"] = "own_spec"
            if task["attempts"].get("own_spec", 0) >= self.max_revisions:
                self.pause(task, "已达到正文修订次数，原问题仍待解决。")
            else:
                task["step"] = "write"
        else:
            self.finish(task, review["status"], review.get("reason"), review=review)


def run_forward(state, graph, materials, store, model_factory, *, timeout,
                first_draft_seconds, max_revisions, checkpoint):
    scheduler = Scheduler(state, graph, max_revisions)
    run = state["run"]
    if run.get("phase") == "paused":
        for task in scheduler.tasks:
            if task["step"] == "paused":
                task.update(step="write", attempts={})
                task.pop("stop_reason", None)
        if run.get("stop_reason") == "first_draft_budget":
            cid = run.get("current_step", {}).get("component_id")
            if cid in scheduler.records:
                scheduler.records[cid]["first_draft_elapsed"] = 0
    run["phase"] = "writing"
    run.pop("stop_reason", None)
    while (task := scheduler.next()) is not None:
        cid, row = task["component_id"], state["components"][task["component_id"]]
        if task["step"] == "review" and scheduler.stale(task):
            scheduler.refresh(task)
        if task["step"] == "write" and task["tag"] != "initial":
            counts = task["attempts"]
            limit = max_revisions if task["tag"] == "own_spec" else max(1, max_revisions)
            if counts.get(task["tag"], 0) >= limit:
                scheduler.pause(task, "已达到该组反馈修订次数。")
                checkpoint()
                continue
        submitted = scheduler.task_input(task)
        run["current_step"] = {"task_id": task["id"], "component_id": cid,
                               "step": task["step"], "tag": task["tag"]}
        checkpoint()
        started = time.monotonic()
        try:
            builtins = row.get("builtin_by_ident")
            if builtins is None:
                builtins = {ident: store.collect(graph.outgoing[ident], graph.nodes,
                            materials.stage1["provenance"], materials.compile_args, materials.alias,
                            ambiguous=getattr(materials, "ambiguous", ())) for ident in row["members"]}
                row["builtin_by_ident"] = builtins
            allotted = timeout
            if task["step"] == "write" and task["tag"] == "initial":
                allotted = min(timeout, first_draft_seconds * len(row["members"]) - row.get("first_draft_elapsed", 0))
                if allotted <= 0:
                    row["status"] = "pending"
                    run.update(phase="paused", stop_reason="first_draft_budget")
                    run.setdefault("events", []).append({"component_id": cid, "kind": "write",
                        "tag": "initial", "elapsed": 0, "rounds": 0, "reads": 0,
                        "runtime_reason": "first_draft_budget"})
                    checkpoint()
                    return
            def timed_factory(role, component):
                model = model_factory(role, component)
                def timed_model(messages, *, timeout):
                    remaining = allotted - (time.monotonic() - started)
                    if remaining <= 0:
                        raise TimeoutError("component task budget exhausted")
                    return model(messages, timeout=min(timeout, remaining))
                return timed_model
            try:
                result = roles.execute(submitted, graph, state["components"], materials, builtins,
                                       timed_factory, timeout=allotted)
            finally:
                if submitted["kind"] == "write" and submitted["tag"] == "initial":
                    row["first_draft_elapsed"] = row.get("first_draft_elapsed", 0) + time.monotonic() - started
            if result.get("error"):
                raise RuntimeError(result["error"])
            telemetry = result.get("telemetry", {})
            run.setdefault("events", []).append({"component_id": cid, "kind": submitted["kind"],
                "tag": submitted["tag"], "elapsed": time.monotonic() - started,
                "rounds": telemetry.get("rounds", 0), "reads": telemetry.get("reads", 0),
                "runtime_reason": "completed"})
            if submitted["kind"] == "write":
                if submitted["tag"] != "initial":
                    task["attempts"][submitted["tag"]] = task["attempts"].get(submitted["tag"], 0) + 1
                scheduler.merge(task, result)
            else:
                scheduler.review(task, result, submitted)
            checkpoint()
        except BaseException as exc:
            reason = getattr(exc, "kind", "timeout" if isinstance(exc, TimeoutError) else "request_failure")
            if (submitted["kind"] == "write" and submitted["tag"] == "initial"
                    and row.get("first_draft_elapsed", 0) >= first_draft_seconds * len(row["members"])):
                reason = "first_draft_budget"
            if isinstance(exc, KeyboardInterrupt):
                reason = "interrupted"
            telemetry = getattr(exc, "telemetry", {})
            run.setdefault("events", []).append({"component_id": cid, "kind": submitted["kind"],
                "tag": submitted["tag"], "elapsed": time.monotonic() - started,
                "rounds": telemetry.get("rounds", 0), "reads": telemetry.get("reads", 0),
                "runtime_reason": reason, "error": str(exc) or type(exc).__name__})
            if not row.get("write_finished"):
                row["status"] = "pending"
            run.update(phase="paused", stop_reason=reason)
            checkpoint()
            if not isinstance(exc, Exception):
                raise
            return
    if any(task["step"] == "paused" for task in scheduler.tasks):
        run.update(phase="paused", stop_reason="incomplete_work")
        checkpoint()
        return
    for task in scheduler.tasks:
        if task["step"] == "waiting":
            scheduler.finish(task, "conditional", "跨组反馈尚缺决定性事实。")
    run.update(phase="reflecting", stop_reason="component_work_settled")
    run.pop("current_step", None)
    checkpoint()
