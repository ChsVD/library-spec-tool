"""Schedule local contract work and preserve feedback continuations by function ID."""
from collections import defaultdict
from copy import deepcopy

from .inputs import digest
from .result import save_review


SUPPLY_FIELDS = ("condition", "available", "needed")
FIRST = {"discover", "write"}


def supplies(row):
    return {key: {field: item[field] for field in SUPPLY_FIELDS}
            for item in row.get("supplies", ()) for key in item["call_ids"]}


def candidate_versions(row):
    return {key: digest(item) for key, item in supplies(row).items()}


def publish(row):
    outgoing = supplies(row)
    versions = {key: digest(item) for key, item in outgoing.items()}
    history = row.setdefault("supply_versions", {})
    for key, item in outgoing.items():
        history[versions[key]] = item
    previous = row.get("published_supplies", {})
    row["published_supplies"] = versions
    return {key: {"before": previous.get(key), "after": versions.get(key)}
            for key in previous.keys() | versions.keys() if previous.get(key) != versions.get(key)}


def incoming(graph, records, ident, *, candidates=False):
    group = set().union(*(set(group) for group in graph.groups.values() if ident in group))
    terms, versions = {}, {}
    for key, site in graph.incoming[ident].items():
        caller = site["caller"]
        if caller not in records:
            continue
        row = records[caller]
        if candidates and caller in group:
            item = supplies(row).get(key)
            version = digest(item) if item else None
        else:
            version = row.get("published_supplies", {}).get(key)
            item = row.get("supply_versions", {}).get(version)
        terms[key], versions[key] = item, version
    return terms, versions


def save_candidate(row, value, builtin):
    spec = value["spec"]
    version = digest(spec)
    previous = row.setdefault("previous_specs", {})
    if row.get("spec_version") != version and "spec" in row:
        previous[row["spec_version"]] = row["spec"]
    previous.pop(version, None)
    row.update({key: value[key] for key in ("spec", "supplies", "evidence", "common_needs") if key in value})
    row.update(spec_version=version, builtin=builtin, status="review_ready")
    history = row.setdefault("supply_versions", {})
    for item in supplies(row).values():
        history[digest(item)] = item


def task(kind, ident, group=(), **fields):
    result = {"kind": kind, "function_id": ident, "component_members": list(group), **fields}
    return {**result, "task_id": digest(result)[:24]}


class Scheduler:
    def __init__(self, state, graph, max_revisions):
        self.run = state["run"]
        self.records = state["records"]
        self.graph = graph
        self.max_revisions = max_revisions
        self.stacks = self.run.setdefault("stacks", {})
        self.group = {ident: key for key, group in graph.groups.items() for ident in group}
        self.validate_stacks()

    def validate_stacks(self):
        if not isinstance(self.stacks, dict):
            raise ValueError("invalid feedback stack storage")
        frames = set()
        for stack_id, stack in self.stacks.items():
            if (not isinstance(stack, dict) or not isinstance(stack.get("frames"), list)
                    or stack.get("status") not in {"active", "closed", "paused"}
                    or bool(stack["frames"]) == (stack["status"] == "closed")):
                raise ValueError(f"invalid feedback stack {stack_id}")
            for frame in stack["frames"]:
                if (not isinstance(frame, dict) or not isinstance(frame.get("id"), str)
                        or frame["id"] in frames or frame.get("function_id") not in self.records
                        or frame["function_id"] not in self.group
                        or frame.get("step") not in {"write", "review", "waiting"}
                        or frame.get("tag") not in {"initial", "own_spec", "callee_question", "upstream_change"}):
                    raise ValueError(f"invalid feedback frame in {stack_id}")
                frames.add(frame["id"])
                for key in ("feedback", "inbox", "returns", "seen_questions"):
                    if not isinstance(frame.get(key), list):
                        raise ValueError(f"invalid feedback frame {key} in {stack_id}")
                for key in ("attempts", "awaiting", "incoming_versions"):
                    if not isinstance(frame.get(key), dict):
                        raise ValueError(f"invalid feedback frame {key} in {stack_id}")
                for reference in [*frame["feedback"], *frame["inbox"], *frame["awaiting"].values()]:
                    try:
                        self.feedback_input(reference)
                    except (TypeError, ValueError, KeyError, IndexError) as exc:
                        raise ValueError(f"invalid feedback reference in {stack_id}") from exc

    def new_frame(self, ident, tag, *, stack=None, feedback=()):
        sequence = self.run.get("frame_sequence", 0) + 1
        self.run["frame_sequence"] = sequence
        frame_id = f"frame-{sequence}"
        if stack is None:
            stack = self.stacks[frame_id] = {"status": "active", "frames": []}
        frame = {"id": frame_id, "function_id": ident, "tag": tag, "step": "write",
                 "feedback": list(feedback), "inbox": [], "awaiting": {}, "returns": [],
                 "attempts": {}, "seen_questions": [], "incoming_versions": {}}
        stack["frames"].append(frame)
        return frame

    def locate(self, frame_id):
        for stack in self.stacks.values():
            for frame in stack["frames"]:
                if frame["id"] == frame_id:
                    return stack, frame
        return None, None

    def top_for(self, ident):
        actionable = []
        for stack in self.stacks.values():
            if (stack["status"] == "active" or stack.get("retry")) and stack["frames"]:
                frame = stack["frames"][-1]
                if frame["function_id"] == ident and frame["step"] != "waiting":
                    actionable.append((stack, frame))
        return min(actionable, key=lambda pair: (pair[0]["status"] != "active", pair[1]["step"] != "review"),
                   default=(None, None))

    def schedule_initial(self):
        known = {frame["function_id"] for stack in self.stacks.values() for frame in stack["frames"]}
        settled = {key for key, group in self.graph.groups.items()
                   if all(self.records[ident].get("initial_settled") for ident in group if ident in self.records)}
        for key, group in self.graph.groups.items():
            if self.graph.parents[key] <= settled:
                for ident in group:
                    if ident in self.records and ident not in known and not self.records[ident].get("write_finished"):
                        self.new_frame(ident, "initial")

    def feedback_input(self, reference):
        if "review_reference" not in reference:
            return reference
        reviewer, version, index = reference["review_reference"]
        review = self.records[reviewer]["reviews"][version]["review"]
        evidence = review["feedback"][index] if index is not None else {"detail": review["reason"]}
        return {"reason": review.get("reason", ""), "detail": review.get("reason", ""), **evidence, **reference}

    def build_task(self, frame):
        ident = frame["function_id"]
        row = self.records[ident]
        key = self.group[ident]
        group = self.graph.groups[key]
        step, tag = frame["step"], frame["tag"]
        if step == "write" and frame["inbox"]:
            frame["feedback"].extend(frame["inbox"])
            frame["inbox"].clear()
        if step == "write":
            frame["feedback"] = list({digest(item): item for item in frame["feedback"]}.values())
        terms, versions = incoming(self.graph, self.records, ident,
                                   candidates=step == "review" or tag != "initial")
        frame.update(incoming_versions=versions, spec_version=row.get("spec_version"))
        kind = ("write" if tag == "initial" else "revise") if step == "write" else "review"
        return task(kind, ident, group, frame_id=frame["id"], tag=tag, spec_version=frame["spec_version"],
                    submission_epoch=frame.get("submission_epoch", 0),
                    incoming_versions=versions, incoming_supplies=terms, outgoing_versions=candidate_versions(row),
                    feedback=[deepcopy(self.feedback_input(reference)) for reference in frame["feedback"]],
                    answers=deepcopy(frame.get("answers", {})),
                    previous_supplies={key: row["supply_versions"][version]
                                       for key, version in frame.get("previous_supplies", {}).items()},
                    supply_changes=deepcopy(frame.get("supply_changes", {})))

    def related(self, left, right):
        def reaches(source, target):
            pending, seen = [target], set()
            while pending:
                key = pending.pop()
                if key == source:
                    return True
                if key not in seen:
                    seen.add(key)
                    pending.extend(self.graph.parents[key])
            return False
        return reaches(left, right) or reaches(right, left)

    def jobs(self, workers):
        self.schedule_initial()
        groups = defaultdict(list)
        for stack in self.stacks.values():
            if stack["status"] != "active" or not stack["frames"]:
                continue
            frame = stack["frames"][-1]
            if frame["step"] == "waiting":
                continue
            if self.top_for(frame["function_id"])[1] is not frame:
                continue
            if frame["step"] == "review" and not all(
                    self.records[peer].get("write_finished")
                    for peer in self.graph.groups[self.group[frame["function_id"]]] if peer in self.records):
                continue
            groups[self.group[frame["function_id"]]].append(frame)
        batches, batch_groups = [], []
        selected = set()
        for key, frames in groups.items():
            if any(self.related(key, other) for other in selected):
                continue
            # One role session per recursive component. Mixed steps settle in separate sessions.
            first = min(frames, key=lambda frame: (frame["step"] != "review", frame["tag"] != "initial"))
            kind = first["step"], first["tag"] == "initial"
            peers = [frame for frame in frames if (frame["step"], frame["tag"] == "initial") == kind]
            recursive = len(self.graph.groups[key]) > 1 or any(
                call["callee"] == first["function_id"]
                for call in self.graph.outgoing[first["function_id"]].values())
            compatible = next((index for index, (mode, ordinary) in enumerate(batch_groups)
                               if ordinary and mode == kind and len(batches[index]) < workers), None)
            if not recursive and compatible is not None:
                batches[compatible].extend(peers)
            elif len(batches) < workers:
                batches.append(peers)
                batch_groups.append((kind, not recursive))
            else:
                continue
            selected.add(key)
        return [[self.build_task(frame) for frame in batch] for batch in batches]

    def pause(self, stack, frame, reason, *, disposition, retry=False):
        stack.update(status="paused", reason=reason, disposition=disposition, retry=retry)
        frame.update(stop_reason=reason, disposition=disposition)
        row = self.records[frame["function_id"]]
        row["status"] = "pending" if disposition == "incomplete" else disposition
        row.pop("reason", None)
        if reason:
            row["reason"] = reason
        if frame["tag"] == "initial" or not row.get("initial_settled"):
            row["initial_settled"] = True
        if not retry:
            for link in frame["returns"]:
                self.return_to(link, frame["function_id"], {}, None, error=reason)

    def reactivate(self):
        for stack in self.stacks.values():
            if stack["status"] == "paused" and stack.get("retry"):
                stack["status"] = "active"
                if stack.pop("format_paused", False):
                    frame = stack["frames"][-1]
                    frame["submission_epoch"] = frame.get("submission_epoch", 0) + 1
                for key in ("retry", "reason", "disposition"):
                    stack.pop(key, None)
                frame = stack["frames"][-1]
                frame.pop("stop_reason", None)
                frame.pop("disposition", None)

    def return_to(self, link, caller, changes, answer, *, error=None):
        stack, frame = self.locate(link["frame_id"])
        if (not frame or link["feedback_id"] not in frame["awaiting"]
                or (stack["status"] != "active" and stack.get("retry"))):
            return
        question = frame["awaiting"].pop(link["feedback_id"])
        if error:
            frame.setdefault("failed_feedback", {})[link["feedback_id"]] = {
                "question": question, "reason": f"上层 {caller} 未能处理反馈。{error}",
            }
        else:
            frame["feedback"].append({**question, "kind": "upstream_change", "source_function_id": caller,
                                      "target_function_id": frame["function_id"], "answer": answer,
                                      "supply_changes": changes})
            frame.setdefault("supply_changes", {}).update(changes)
        if frame["awaiting"]:
            return
        if failed := frame.get("failed_feedback"):
            self.pause(stack, frame, " ".join(dict.fromkeys(row["reason"] for row in failed.values())),
                       disposition="conditional")
        else:
            frame.update(step="write", tag="upstream_change")

    def publish_changes(self, frame, changes, links):
        caller = frame["function_id"]
        targets = defaultdict(dict)
        for key, change in changes.items():
            site = self.graph.calls.get(key, {})
            callee = site.get("callee")
            if callee in self.records:
                targets[callee][key] = change
        returned = {self.locate(link["frame_id"])[1]["function_id"] for link in links
                    if self.locate(link["frame_id"])[1] is not None}
        for callee, affected in targets.items():
            row = self.records[callee]
            if callee in returned or not row.get("write_finished") or "spec" not in row:
                continue
            _, active = self.top_for(callee)
            current = row.get("reviews", {}).get(row.get("current_review_id"), {})
            used = active["incoming_versions"] if active else current.get("incoming_versions", {})
            effective = {key: change for key, change in affected.items() if used.get(key) != change["after"]}
            if not effective:
                continue
            update = {"kind": "upstream_change", "source_function_id": caller, "target_function_id": callee,
                      "call_ids": sorted(effective), "supply_changes": effective,
                      "feedback_id": digest([caller, callee, effective])[:24]}
            if active:
                active["inbox"].append(update)
            elif not any(waiting["function_id"] == callee and stack["status"] == "active"
                         for stack in self.stacks.values() for waiting in stack["frames"]
                         if waiting["step"] == "waiting"):
                self.new_frame(callee, "upstream_change", feedback=[update])
            else:
                for stack in self.stacks.values():
                    for waiting in stack["frames"]:
                        if (stack["status"] == "active" and waiting["function_id"] == callee
                                and waiting["step"] == "waiting"):
                            waiting["inbox"].append(update)

    def accept(self, stack, frame, review):
        ident = frame["function_id"]
        row = self.records[ident]
        row.update(status=review["status"], initial_settled=True)
        row.pop("reason", None)
        changes = publish(row)
        answers = frame.get("answers", {})
        resolved = set(review.get("resolved_feedback_ids", []))
        links = frame["returns"]
        deferred, delivered = [], []
        active_feedback = {entry.get("feedback_id") for entry in frame["feedback"]}
        for link in links:
            related = {key: changes[key] for key in link["call_ids"] if key in changes}
            answer = answers.get(link["feedback_id"])
            confirmed = link["feedback_id"] in resolved or not resolved
            if confirmed and (related or answer) and link["feedback_id"] in active_feedback:
                _, recipient = self.locate(link["frame_id"])
                if recipient:
                    callee = recipient["function_id"]
                    affected = {key: change for key, change in changes.items()
                                if self.graph.calls.get(key, {}).get("callee") == callee}
                    self.return_to(link, ident, affected, answer)
                    delivered.append(link)
            elif any(entry.get("feedback_id") == link["feedback_id"] for entry in frame["inbox"]):
                deferred.append(link)
            else:
                self.return_to(link, ident, {}, None, error="审核未确认对原反馈的答复。")
        self.publish_changes(frame, changes, [*delivered, *deferred])
        frame["returns"] = deferred
        if frame["inbox"]:
            frame.update(step="write", tag=("callee_question" if deferred else "upstream_change"),
                         feedback=[], attempts={}, answers={})
            return
        if stack["frames"][-1]["id"] != frame["id"]:
            raise RuntimeError("only the active feedback frame can be accepted")
        stack["frames"].pop()
        if not stack["frames"]:
            stack.update(status="closed", disposition="accepted")
            stack.pop("reason", None)

    def question(self, stack, frame, review, items):
        origin = frame["function_id"]
        linked = []
        for index, item in items:
            target = item["target_function_id"]
            call_ids = sorted(item.get("call_ids", []))
            anchor = digest([origin, target, call_ids, review.get("reason")])
            version = {key: frame["incoming_versions"].get(key) for key in call_ids}
            replies = sorted({digest([entry.get("answer"), entry.get("supply_changes")])
                              for entry in frame["feedback"] if entry.get("kind") == "upstream_change"
                              and entry.get("source_function_id") == target
                              and set(entry.get("call_ids", [])) & set(call_ids)})
            feedback_id = digest([anchor, version, replies, item.get("evidence")])[:24]
            if (feedback_id in frame["seen_questions"] or target not in self.records
                    or "spec" not in self.records[target] or any(row[1]["feedback_id"] == feedback_id for row in linked)):
                continue
            question = {"review_reference": [origin, self.records[origin]["current_review_id"], index],
                        "kind": "upstream", "call_ids": call_ids, "target_function_id": target,
                        "source_function_id": origin, "feedback_id": feedback_id, "supply_versions": version}
            linked.append((target, question))
        if not linked:
            self.pause(stack, frame, "原供需仍缺少决定性事实。", disposition="conditional")
            return
        frame["step"] = "waiting"
        self.records[origin]["status"] = "conditional"
        self.records[origin].pop("reason", None)
        # Register every continuation before dispatching any authority.
        for _, question in linked:
            feedback_id = question["feedback_id"]
            frame["seen_questions"].append(feedback_id)
            frame["awaiting"][feedback_id] = question
        for target, question in linked:
            _, authority = self.top_for(target)
            if authority:
                authority["inbox"].append(question)
                if authority["step"] == "write" and authority["tag"] != "initial":
                    authority["tag"] = "callee_question"
            else:
                lower = [candidate for candidate in stack["frames"] if candidate["function_id"] == target]
                history = [entry for candidate in lower for entry in (
                    candidate["feedback"] + candidate["inbox"] + list(candidate["awaiting"].values()))]
                nest = stack if stack["frames"][-1] is frame else None
                authority = self.new_frame(target, "callee_question", stack=nest, feedback=[*history, question])
                authority["seen_questions"] = list(dict.fromkeys(
                    seen for candidate in lower for seen in candidate["seen_questions"]))
            authority["returns"].append({"frame_id": frame["id"], "feedback_id": question["feedback_id"],
                                         "call_ids": question["call_ids"]})

    def finish_write(self, stack, frame, item, value, builtin):
        row = self.records[frame["function_id"]]
        if item["kind"] == "write":
            row["write_finished"] = True
        else:
            row["revisions"] += 1
            counts = frame["attempts"]
            counts[frame["tag"]] = counts.get(frame["tag"], 0) + 1
        if "cannot_revise" in value:
            self.pause(stack, frame, value["cannot_revise"], disposition="conditional")
            return
        if item["tag"] == "own_spec" and value["spec"] == row["spec"]:
            current_review = row["reviews"][row["current_review_id"]]
            if current_review["incoming_versions"] == item["incoming_versions"]:
                self.pause(stack, frame, "正文修订未处理原审核意见。", disposition="conditional")
                return
        previous = supplies(row)
        save_candidate(row, value, builtin)
        current = supplies(row)
        frame.update(step="review", previous_supplies={key: digest(terms) for key, terms in previous.items()})
        frame.setdefault("answers", {}).update(value.get("answers", {}))
        frame["supply_changes"] = {key: {"before": digest(previous[key]) if key in previous else None,
                                         "after": digest(current[key]) if key in current else None}
                                   for key in previous.keys() | current.keys() if previous.get(key) != current.get(key)}

    def finish_review(self, stack, frame, item, review):
        row = self.records[frame["function_id"]]
        _, versions = incoming(self.graph, self.records, frame["function_id"], candidates=True)
        if versions != item["incoming_versions"]:
            frame.update(step="write", tag="upstream_change")
            row.update(status="revise_ready", reason="审核期间上层供需版本已更新。")
            return
        feedback = review.get("feedback", ())
        upstream = [(index, entry) for index, entry in enumerate(feedback) if entry.get("kind") == "upstream"]
        if upstream:
            self.question(stack, frame, review, upstream)
        elif review["status"] == "blocked":
            self.pause(stack, frame, "局部审核确认存在合法反例。", disposition="blocked")
        elif review["status"] == "revise":
            if frame["attempts"].get("own_spec", 0) >= self.max_revisions:
                self.pause(stack, frame, "已达到正文修订次数。", disposition="conditional")
            else:
                own = [index for index, entry in enumerate(feedback) if entry.get("kind") == "own_spec"]
                ident = frame["function_id"]
                references = [{"kind": "own_spec", "source_function_id": ident, "target_function_id": ident,
                               "review_reference": [ident, row["current_review_id"], index],
                               "feedback_id": digest([ident, row["current_review_id"], index])[:24]}
                              for index in (own or [None])]
                frame.update(step="write", tag="own_spec", feedback=[*frame["feedback"], *references])
                row["status"] = "revise_ready"
                row.pop("reason", None)
        elif review["status"] in {"approved", "conditional"}:
            self.accept(stack, frame, review)
        else:
            self.pause(stack, frame, "本轮材料仍缺少决定性事实。", disposition="conditional")

    def settle(self, batch, result):
        # A streaming result can arrive again in the final aggregate. Task IDs make
        # applying its review and feedback continuations exactly once durable.
        batch = [item for item in batch if item["task_id"] not in
                 self.records[item["function_id"]].get("completed_tasks", [])]
        for item in batch:
            ident = item["function_id"]
            issue = result.get("format_errors", {}).get(ident)
            if issue:
                row = self.records[ident]
                counters = row.setdefault("submission_errors", {})
                previous = counters.get(item["task_id"], {}).get("attempts", 0)
                counters[item["task_id"]] = dict(issue)
                count = max(0, issue.get("attempts", 0) - previous)
                if count:
                    reasons = self.run.setdefault("runtime_counts", {})
                    reasons["submission_format"] = reasons.get("submission_format", 0) + count
                    self.run.setdefault("runtime_events", []).append({
                        "function_id": ident, "task_id": item["task_id"],
                        "runtime_reason": "submission_format", **issue})
                if issue.get("paused"):
                    stack, frame = self.locate(item["frame_id"])
                    self.pause(stack, frame, issue["error"], disposition="incomplete", retry=True)
                    stack["format_paused"] = True
        accepted = [item for item in batch if item["function_id"] in result.get("values", {})]
        # Save every accepted body/review before dispatching any of their feedback.
        for item in accepted:
            ident = item["function_id"]
            stack, frame = self.locate(item["frame_id"])
            value = result["values"][ident]
            if item["kind"] == "review":
                bindings = result.get("review_inputs", {}).get(ident, {})
                save_review(self.records[ident], value, result.get("inputs_sha256"),
                            incoming_versions=item["incoming_versions"], outgoing_versions=item["outgoing_versions"],
                            material_refs=bindings.get("material_references", result.get("material_references", [])))
            else:
                self.finish_write(stack, frame, item, value, result["builtins"][ident])
                self.records[ident]["material_references"] = deepcopy(result.get(
                    "material_references_by_function", {}).get(ident, result.get("material_references", [])))
                self.records[ident]["compilation_contexts"] = deepcopy(result.get(
                    "compilation_contexts_by_function", {}).get(ident, []))
            self.records[ident].setdefault("completed_tasks", []).append(item["task_id"])
        for item in accepted:
            if item["kind"] == "review":
                stack, frame = self.locate(item["frame_id"])
                self.finish_review(stack, frame, item, result["values"][item["function_id"]])
        error = result.get("error")
        if error:
            reason = result.get("runtime_reason", "request_failure")
            counts = self.run.setdefault("runtime_counts", {})
            counts[reason] = counts.get(reason, 0) + 1
            self.run.setdefault("runtime_events", []).append({
                "runtime_reason": reason, "error": error,
                "function_ids": [item["function_id"] for item in batch if item not in accepted]})
            for item in batch:
                if item in accepted:
                    continue
                stack, frame = self.locate(item["frame_id"])
                if stack.get("format_paused"):
                    continue
                expired = item["kind"] == "write" and result.get("first_draft_expired", False)
                row = self.records[item["function_id"]]
                if expired:
                    row.update(write_finished=True, first_draft_expired=True)
                self.pause(stack, frame, error, disposition="incomplete", retry=not expired)

    def stop(self):
        retrying = any(stack["status"] == "paused" and stack.get("retry") for stack in self.stacks.values())
        waiting = [stack for stack in self.stacks.values() if stack["status"] == "active" and stack["frames"]]
        if retrying:
            for stack in waiting:
                stack["reason"] = "等待反馈链中的暂停任务。"
            self.run.update(phase="paused", stop_reason="runtime_paused")
        else:
            for stack in waiting:
                frame = stack["frames"][-1]
                self.pause(stack, frame, "反馈链仍缺决定性事实，等待外部补证。", disposition="conditional")
            self.run.update(phase="reflecting", stop_reason="function_limit" if self.run["not_admitted"]
                            else "local_work_settled")
