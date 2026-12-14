"""Durable, component-level forward work on a frozen condensation graph.

One queue item owns an entire SCC. Only cross-component questions create
continuations; a writer's candidate is checkpointed before its reviewer starts.
"""
from collections import deque
from copy import deepcopy
import time

from stage2.inputs import digest

from . import roles
from .history import (answer_snapshot_ids, apply_issues, candidate, draft_version, lower_spec_versions, matches_snapshot,
                      open_issues, publication_inputs, publication_is_refuted, save_snapshot, supplies)


TAGS = {"initial", "own_spec", "callee_question", "upstream_change"}
UNCHANGED_REVISION = "相同的问题、组稿及证据已审核，仍待新的修订依据。"
NO_UPSTREAM_FACTS = "上层尚未提供解决原问题的新事实。"


def feedback_id(cid, item, reason, incoming_versions):
    keys = item.get("call_ids", [item.get("call_id")])
    reference = item.get("issue_id", item.get("question", reason))
    return digest([cid, item.get("target_component_id"), sorted(keys), reference,
                   {key: incoming_versions.get(key) for key in keys}])[:24]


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
        row = self.records[cid]
        terms, versions = self.incoming(cid)
        if task["step"] == "write":
            task["incoming_versions"] = versions
            task["lower_spec_versions"] = lower_spec_versions(cid, self.records, self.groups, self.graph.calls)
        else:
            snapshot_id = self.preserve_legacy(row, task["incoming_versions"], task.get("answers"))
            task["staged"].setdefault("snapshot_id", snapshot_id)
        return {"kind": task["step"], "component_id": cid,
                "members": list(row["members"]), "tag": task["tag"], "history_protocol": 1,
                "task_id": digest([task["id"], task["step"], task["tag"],
                                   task.get("attempts"), row.get("current_snapshot_id"),
                                   task["incoming_versions"]])[:24],
                "snapshot_id": row.get("current_snapshot_id"),
                "lower_spec_versions": deepcopy(task.get("lower_spec_versions", {})),
                "active_answers": deepcopy(task.get("answers", {})),
                "pending_local_revision": deepcopy(task.get("pending_local_revision")),
                "feedback": deepcopy(task["feedback"]), "incoming_supplies": deepcopy(terms),
                "incoming_versions": deepcopy(task["incoming_versions"]),
                "previous_supplies": deepcopy(task.get("previous_supplies", {})),
                "supply_changes": deepcopy(task.get("supply_changes", {}))}

    def stale(self, task):
        cid = task["component_id"]
        staged = task.get("staged", {})
        return (task.get("incoming_versions") != self.incoming(cid)[1]
                or (staged.get("snapshot_id") is not None
                    and not matches_snapshot(self.records[cid], staged["snapshot_id"])))

    def snapshot_inputs(self, row, incoming_versions, writer_hash=None, lower_versions=None):
        materials = row.get("material_references", [])
        material_id = digest(materials)
        self.state.setdefault("material_sets", {}).setdefault(material_id, deepcopy(materials))
        return {"incoming_versions": incoming_versions, "writer_inputs_sha256": writer_hash,
                **({"lower_spec_versions": lower_versions} if lower_versions is not None else {}),
                "graph_sha256": self.state.get("graph_sha256"), "frozen_sha256": self.state.get("frozen_sha256"),
                "stage1_sha256": self.state.get("identity", {}).get("stage1_sha256"),
                "materials_sha256": self.state.get("identity", {}).get("materials_sha256"),
                "material_references_ref": material_id,
                "material_packet_sha256": digest(row.get("material_packet", {})),
                "compilation_contexts_sha256": digest(row.get("compilation_contexts", [])),
                "consulted_evidence_sha256": digest(sorted({digest(item) for item in
                    [*materials, *row.get("compilation_contexts", [])]}))}

    def preserve_legacy(self, row, incoming_versions, answers=None):
        snapshot_id = row.get("current_snapshot_id")
        if snapshot_id is None and "specs" in row:
            snapshot_id = save_snapshot(row, task_id=None, tag=None, legacy=True,
                                        writer={"answers": answers} if answers else None,
                                        input_versions=self.snapshot_inputs(row, incoming_versions))
        return snapshot_id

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
        self.preserve_legacy(row, row.get("review_incoming_versions"))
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
        for field in ("final_status", "final_reason", "current_reverse_id"):
            row.pop(field, None)
        task["previous_supplies"] = previous
        amendments, withdrawals = value.get("answers", {}), value.get("withdrawn_answers", {})
        answers = {**task.get("answers", {}), **amendments}
        for key in withdrawals:
            answers.pop(key, None)
        task["answers"] = answers
        writer = value
        if answers or amendments or withdrawals:
            previous_id = row.get("current_snapshot_id")
            previous_snapshot = row.get("snapshots", {}).get(previous_id, {})
            sources = answer_snapshot_ids(previous_snapshot, previous_id)
            writer = {**value, "answers": answers, "answer_updates": sorted(amendments),
                      "answer_sources": {key: sources[key] for key in answers if key in sources and key not in amendments}}
        snapshot_id = save_snapshot(row, task_id=task["id"], tag=task["tag"], writer=writer,
                                    input_versions=self.snapshot_inputs(row, task["incoming_versions"],
                                                                         result.get("inputs_sha256"),
                                                                         task.get("lower_spec_versions")))
        task["staged"] = {"draft_version": row["draft_version"], "snapshot_id": snapshot_id}
        task["step"] = "review"
        row["write_finished"] = True

    def publish(self, cid):
        row = self.records[cid]
        previous = row.get("published_supplies", {})
        versions = {key: digest(terms) for key, terms in supplies(row).items()}
        history = row.setdefault("supply_versions", {})
        history.update({digest(terms): terms for terms in supplies(row).values()})
        row["published_supplies"] = versions
        row["published_incoming_versions"] = self.incoming(cid)[1]
        return {key: {"before": previous.get(key), "after": versions.get(key)}
                for key in previous.keys() | versions.keys() if previous.get(key) != versions.get(key)}

    def revoke(self, cid, *, reason, source):
        row = self.records[cid]
        previous = row.get("published_supplies", {})
        if not previous:
            return {}
        changes = {key: {"before": version, "after": None} for key, version in previous.items()}
        row["published_supplies"] = {}
        for field in ("final_status", "final_reason", "current_reverse_id"):
            row.pop(field, None)
        row.setdefault("publication_revocations", []).append({"source_component_id": source, "reason": reason,
            "snapshot_id": row.get("current_snapshot_id"), "incoming_versions": deepcopy(publication_inputs(row)),
            "supply_changes": deepcopy(changes)})
        return changes

    def revoke_refuted(self, cid, reason):
        if publication_is_refuted(self.records[cid]):
            changes = self.revoke(cid, reason=reason or "审核发现当前组稿有错误。", source=cid)
            self.notify(cid, changes, set())

    def notify(self, cid, changes, returned):
        pending = deque([(cid, changes, returned)])
        while pending:
            source, changes, returned = pending.popleft()
            targets = {}
            for key, change in changes.items():
                target = self.groups.get(self.graph.calls[key].get("callee"))
                if target and target != source:
                    targets.setdefault(target, {})[key] = change
            for target, affected in targets.items():
                row = self.records[target]
                grounded = publication_inputs(row)
                reviewed = row.get("review_incoming_versions") or grounded
                active = self.active(target)
                used = active.get("incoming_versions", reviewed) if active else reviewed
                outdated = {key: change for key, change in affected.items() if used.get(key) != change["after"]}
                obsolete_publication = any(key in grounded and grounded[key] != change["after"]
                                           for key, change in affected.items())
                obsolete_review = any(reviewed.get(key) != change["after"] for key, change in affected.items())
                reason = "入口供需已更新，当前组稿需要重新审核。"
                if obsolete_publication:
                    revoked = self.revoke(target, reason=reason, source=source)
                    if revoked:
                        pending.append((target, revoked, set()))
                if obsolete_review or obsolete_publication:
                    for field in ("final_status", "final_reason", "current_reverse_id"):
                        row.pop(field, None)
                    if row.get("status") == "approved":
                        row.update(status="conditional", reason=reason)
                if not row.get("write_finished") or not outdated or target in returned:
                    continue
                feedback = {"kind": "upstream_change", "source_component_id": source,
                            "target_component_id": target, "call_ids": sorted(outdated), "supply_changes": outdated}
                if active:
                    active["feedback"].append(feedback)
                    if active["step"] != "waiting":
                        self.refresh(active)
                else:
                    self.new(target, "upstream_change", [feedback])

    def finish(self, task, status, reason=None, *, review=None, reviewed_snapshot_id=None):
        cid, row = task["component_id"], self.records[task["component_id"]]
        current = "incoming_versions" not in task or not self.stale(task)
        if status == "approved" and open_issues(row):
            status, reason = "conditional", "当前组稿仍有未解决的审核问题。"
            if review is not None:
                review = {**review, "status": status, "reason": reason}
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
        changes = {}
        refuted = publication_is_refuted(row)
        accepted = current and not refuted and status in {"approved", "conditional"}
        if current and refuted:
            changes = self.revoke(cid, reason=reason or "审核发现当前组稿有错误。", source=cid)
        elif accepted:
            changes = self.publish(cid)
        snapshot = row.get("snapshots", {}).get(reviewed_snapshot_id, {}) if accepted else {}
        answers = snapshot.get("writer", {}).get("answers", {})
        sources = answer_snapshot_ids(snapshot, reviewed_snapshot_id)
        task["supply_changes"] = changes
        returned = set()
        for returned_id in task["returns"]:
            link = next(item for item in self.feedback if item["feedback_id"] == returned_id)
            waiting = next(item for item in self.tasks if item["id"] == link["origin_task"])
            answer = answers.get(returned_id)
            related = {key: change for key, change in changes.items() if key in link["call_ids"]}
            link.update(status="returned", answer=answer, supply_changes=related, outcome=status)
            if answer:
                link.update(answer_snapshot_id=reviewed_snapshot_id, answer_source_snapshot_id=sources.get(returned_id))
            if self.return_reply(waiting, link):
                returned.add(waiting["component_id"])
        self.notify(cid, changes, returned)

    def legacy_batch_ids(self, waiting):
        """Recover the active batch of a checkpoint saved before batch IDs."""
        cid = waiting["component_id"]
        latest, earlier = set(), set()
        for entry in self.records[cid].get("reviews", []):
            review = entry["review"]
            if entry.get("stale") or review.get("status") not in ("revise", "conditional"):
                continue
            earlier.update(latest)
            versions = entry.get("incoming_versions", {})
            latest = {feedback_id(cid, item, review.get("reason"), versions)
                      for item in [*review.get("questions", []), *review.get("feedback", [])]
                      if (item.get("kind") == "upstream" or "question" in item) and (
                          item.get("call_ids") or item.get("call_id"))}
        recovered = [item["feedback_id"] for item in self.feedback
                     if item["origin_task"] == waiting["id"] and item["feedback_id"] in latest - earlier]
        return recovered if set(waiting["awaiting"]).issubset(recovered) else list(waiting["awaiting"])

    def local_revision(self, cid, entry):
        review = entry["review"]
        feedback = [item for item in review.get("feedback", [])
                    if item.get("kind") == "own_spec" and item.get("target_component_id") == cid]
        if review.get("status") != "revise" or not feedback:
            return None
        issues = open_issues(self.records[cid])
        issue_ids = {item["issue_id"] for item in feedback if item.get("issue_id") in issues}
        if any("issue_id" not in item for item in feedback):
            reviewed = set(entry.get("new_issue_ids", [])) | {u["issue_id"] for u in review.get("issue_updates", [])}
            issue_ids.update(key for key in reviewed if issues.get(key, {}).get("kind") == "spec_error")
        return {"review_id": entry.get("task_id"), "snapshot_id": entry.get("snapshot_id"),
                "reason": review.get("reason", ""), "issue_ids": sorted(issue_ids), "feedback": deepcopy(feedback)}

    def legacy_local_revision(self, waiting):
        cid = waiting["component_id"]
        row = self.records[cid]
        staged = waiting.get("staged", {})
        entry = next((entry for entry in reversed(row.get("reviews", [])) if not entry.get("stale")), None)
        if (entry and entry["review"] == row.get("review") and staged.get("draft_version") == draft_version(row)
                and entry.get("draft_version") == staged["draft_version"]
                and entry.get("snapshot_id") == staged.get("snapshot_id")
                and entry.get("incoming_versions") == waiting["incoming_versions"]):
            return self.local_revision(cid, entry)
        return None

    def revise_local(self, task):
        task["tag"] = "own_spec"
        task.pop("staged", None)
        if task["attempts"].get("own_spec", 0) >= self.max_revisions:
            self.pause(task, "已达到正文修订次数，原问题仍待解决。")
        else:
            task["step"] = "write"

    def settle_revision_conditionally(self, task, entry, reason):
        review = entry["review"]
        entry.update(reported_status="revise", reported_reason=review.get("reason", ""))
        review.update(status="conditional", reason=reason)
        self.finish(task, "conditional", reason, review=review)

    def return_reply(self, waiting, link):
        returned_id = link["feedback_id"]
        if waiting["step"] != "waiting" or returned_id not in waiting["awaiting"]:
            return False
        if "awaiting_batch" not in waiting:
            waiting["awaiting_batch"] = self.legacy_batch_ids(waiting)
        waiting["awaiting"].remove(returned_id)
        waiting["feedback"].append(deepcopy(link))
        if waiting["awaiting"]:
            return True
        batch = set(waiting.pop("awaiting_batch"))
        useful_reply = any(item["feedback_id"] in batch and item["status"] == "returned"
                           and item["outcome"] in {"approved", "conditional"}
                           and (item["answer"] or item["supply_changes"]) for item in self.feedback)
        incoming_changed = waiting["incoming_versions"] != self.incoming(waiting["component_id"])[1]
        pending_local = waiting.get("pending_local_revision") or self.legacy_local_revision(waiting)
        if pending_local:
            waiting["pending_local_revision"] = pending_local
        if useful_reply or incoming_changed:
            waiting.update(step="write", tag="upstream_change")
            waiting.pop("staged", None)
        elif pending_local and not pending_local.get("unchanged_evidence"):
            self.revise_local(waiting)
        elif pending_local:
            entry = next(entry for entry in reversed(self.records[waiting["component_id"]]["reviews"])
                         if entry.get("task_id") == pending_local["review_id"] and not entry.get("stale"))
            self.settle_revision_conditionally(waiting, entry, UNCHANGED_REVISION)
        else:
            self.finish(waiting, "conditional", NO_UPSTREAM_FACTS)
        return True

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
            if "issue_id" in item and item["issue_id"] not in open_issues(self.records[cid]):
                continue
            fingerprint = feedback_id(cid, item, review.get("reason"), task["incoming_versions"])
            if any(entry["feedback_id"] == fingerprint for entry in [*self.feedback, *linked]):
                continue
            linked.append({**deepcopy(item), "kind": "callee_question", "feedback_id": fingerprint,
                           "source_component_id": cid, "target_component_id": target,
                           "origin_task": task["id"], "call_ids": sorted(keys), "status": "waiting",
                           "reason": review.get("reason", "")})
        if not linked:
            return False
        batch = [link["feedback_id"] for link in linked]
        task.update(step="waiting", awaiting=batch.copy(), awaiting_batch=batch)
        self.records[cid].update(status="conditional", initial_settled=True)
        for link in linked:
            self.feedback.append(link)
            target = link["target_component_id"]
            authority = self.active(target)
            if authority is None:
                authority = self.new(target, "callee_question", [deepcopy(link)])
            else:
                authority["feedback"].append(deepcopy(link))
                if authority["step"] not in {"paused", "waiting"}:
                    authority.update(step="write", tag="callee_question")
                    authority.pop("staged", None)
            authority["returns"].append(link["feedback_id"])
        return True

    def review(self, task, result, submitted):
        cid, row = task["component_id"], self.records[task["component_id"]]
        review = deepcopy(result["value"])
        snapshot_id = task["staged"].get("snapshot_id")
        snapshot = row.get("snapshots", {}).get(snapshot_id, {})
        material_id = snapshot.get("input_versions", {}).get("material_references_ref")
        history = {"task_id": submitted["task_id"], "tag": task["tag"], "review": review,
                   "snapshot_id": snapshot_id, "review_inputs_sha256": result.get("inputs_sha256"),
                   "draft_version": task["staged"]["draft_version"],
                   "incoming_versions": deepcopy(task["incoming_versions"]),
                   "material_references_ref": material_id}
        row.setdefault("reviews", []).append(history)
        if self.stale(task):
            history["stale"] = True
            self.refresh(task)
            return
        issue_ids = apply_issues(row, review, snapshot_id=snapshot_id, review_id=submitted["task_id"],
                                 incoming_versions=task["incoming_versions"])
        if issue_ids:
            history["new_issue_ids"] = issue_ids
        for item in review.get("feedback", []):
            if "issue_index" in item:
                item["issue_id"] = issue_ids[item.pop("issue_index")]
        if review["status"] == "approved" and open_issues(row):
            history["reported_status"] = "approved"
            review.update(status="conditional", reason="当前组稿仍有未解决的审核问题。")
        row["review"] = deepcopy(review)
        row["review_incoming_versions"] = deepcopy(task["incoming_versions"])
        local = self.local_revision(cid, history)
        if local:
            task["pending_local_revision"] = local
        else:
            task.pop("pending_local_revision", None)
        upstream_only = not local and any(item.get("kind") == "upstream" or "question" in item
                                          for item in [*review.get("questions", []), *review.get("feedback", [])])
        issues = open_issues(row)
        repeated_revision = False
        if review["status"] == "revise" and not upstream_only and issues and snapshot:
            writer = snapshot["writer"]
            evidence = {"candidate": candidate(snapshot), "issue_ids": sorted(issues),
                        "incoming_versions": task["incoming_versions"],
                        "consulted_evidence": snapshot["input_versions"]["consulted_evidence_sha256"],
                        "issue_answers": writer.get("issue_answers", {}), "answers": writer.get("answers", {})}
            if local:
                evidence["local_revision"] = sorted((item.get("issue_id", ""), sorted(item.get("call_ids", [])))
                                                    for item in local["feedback"])
            fingerprint = digest(evidence)
            history["revision_evidence"] = fingerprint
            repeated_revision = any(entry.get("revision_evidence") == fingerprint for entry in row["reviews"][:-1])
            if local and repeated_revision:
                local["unchanged_evidence"] = True
        if review["status"] in {"revise", "conditional"} and self.questions(task, review):
            self.revoke_refuted(cid, review.get("reason"))
            return
        if review["status"] == "revise":
            if repeated_revision or upstream_only:
                reason = UNCHANGED_REVISION if repeated_revision else NO_UPSTREAM_FACTS
                self.settle_revision_conditionally(task, history, reason)
                return
            self.revoke_refuted(cid, review.get("reason"))
            task["feedback"].append(deepcopy(review))
            self.revise_local(task)
        else:
            self.finish(task, review["status"], review.get("reason"), review=review, reviewed_snapshot_id=snapshot_id)


def run_forward(state, graph, materials, store, model_factory, *, timeout,
                first_draft_seconds, max_revisions, checkpoint):
    scheduler = Scheduler(state, graph, max_revisions)
    run = state["run"]
    for cid, row in scheduler.records.items():
        scheduler.revoke_refuted(cid, row.get("reason"))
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
