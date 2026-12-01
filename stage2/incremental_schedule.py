"""Versioned stage-two tasks and atomic checkpoint state transitions."""
from copy import deepcopy

from .local_matches import binding, dependent_calls
from .member_batches import member_order
from .schedule import UNRESOLVED_DISCOVERY_KINDS, digest, plan, task_description


CHECKPOINT_VERSION = 3
RULES_VERSION = 5
ROLES = {
    "discover": "edge",
    "generate": "write",
    "revise_body": "write",
    "revise_requirement": "write",
    "review_body": "review",
    "review_requirement": "review",
    "compare_call": "review",
}


def new_checkpoint(stage1_path, identity):
    return {
        "schema_version": 1,
        "checkpoint_version": CHECKPOINT_VERSION,
        "identity": identity,
        "stage1_result": str(stage1_path),
        "formal_call_validation": "not_run",
        "function_records": {},
        "call_records": {},
        "run": {"rules_version": RULES_VERSION, "discovery": {}, "overlay": {},
                "pending": {}, "settled": {}},
    }


def checked_body(review):
    return {key: review[key] for key in ("status", "reason", "open_obligations", "evidence") if key in review}


def body_content(draft):
    result = {key: draft[key] for key in ("purpose", "symbols", "assumptions", "cases", "uncovered")}
    result["common_needs"] = [{key: item[key] for key in ("kind", "use", "need")} for item in draft["common_needs"]]
    return result


def call_basis(audit, check=None):
    row = {key: value for key, value in audit.items() if key != "prior_calls"}
    if check is not None and not check.get("uses_prior_context"):
        refs = set(check.get("prior_call_dependencies", ()))
        if check.get("local_match"):
            refs.update(dependent_calls(audit, check["local_match"]))
        row["prior_calls"] = {key: audit["prior_calls"].get(key) for key in sorted(refs)}
    else:
        row["prior_calls"] = audit["prior_calls"]
    return digest(row)


def current_check(record, audit):
    check = record.get("check")
    if (check and not record.get("refresh_after_body_change")
            and record.get("check_basis") == call_basis(audit, check)):
        return check
    return None


def body_is_preserved(previous, new):
    if new["status"] == "blocked":
        return False
    known = {digest(item) for item in previous["open_obligations"]}
    return all(digest(item) in known for item in new["open_obligations"])


class IncrementalSchedule:
    def __init__(self, stage1, materials, audit_calls, *, max_revisions, stop_after_functions):
        self.stage1 = stage1
        self.materials = materials
        self._audit_calls = audit_calls
        self.max_revisions = max_revisions
        self.stop_after_functions = stop_after_functions
        self._plan_key = None

    def planned(self, state):
        run = state["run"]
        if "graph_baseline" not in run:
            run["graph_baseline"] = deepcopy(self.stage1["graph"])
        key = digest([run["overlay"], run["discovery"]])
        if key != self._plan_key:
            self._planned = plan({**self.stage1, "graph": run["graph_baseline"]}, run["overlay"], self.materials, run["discovery"])
            self._plan_key = key
        return self._planned

    def active_functions(self, state):
        _, _, _, outgoing, _, _ = self.planned(state)
        active = {}
        for ident, record in state["function_records"].items():
            if "draft" not in record:
                continue
            rows = [state["call_records"].get(key, {}).get("requirement") for key in sorted(outgoing[ident])]
            active[ident] = {
                "draft": {**record["draft"], "call_requirements": [row for row in rows if row is not None]},
                "body_review": record["body_review"],
                "status": record["body_review"]["status"],
            }
        return active

    def audits(self, state, active, only=None):
        _, nodes, calls, outgoing, _, _ = self.planned(state)
        if only is None:
            only = [key for key, call in calls.items() if call["caller"] in active]
        only = list(only)
        callers = {calls[key]["caller"] for key in only}
        chosen = {key: call for ident in sorted(callers) for key, call in outgoing[ident].items()}
        audits = self._audit_calls(chosen, active, outgoing, nodes, self.materials)
        current_checks = {}

        def source_order(key):
            loc = calls[key]["location"]
            return (calls[key]["caller"], loc.get("path") or "", loc.get("line") or 0,
                    loc.get("column") or 0, key)

        for key in sorted(chosen, key=source_order):
            row = audits[key]
            for prior_id, provider in row["prior_calls"].items():
                if prior_id in current_checks:
                    check = current_checks[prior_id]
                    row["prior_calls"][prior_id] = {**provider, "call_review": {
                        field: check[field] for field in ("status", "reason")}}
            if check := current_check(state["call_records"][key], row):
                current_checks[key] = check
        return {key: audits[key] for key in only}

    def task(self, state, kind, ident, basis, *, call_id=None, finding=None):
        task = {"kind": kind, "role": ROLES[kind], "function_id": ident, "basis": digest(basis)}
        if call_id is not None:
            task["call_id"] = call_id
        if finding is not None:
            task["finding"] = finding
        task["task_id"] = digest([RULES_VERSION, task])
        task["material_versions"] = state["identity"]["materials_sha256"]
        task["context_chars"] = state["identity"]["max_chars"]
        return task

    def context(self, state, task, active):
        scope, nodes, calls, outgoing, incoming, dependencies = self.planned(state)
        ident = task["function_id"]
        component = next(group["functions"] for group in scope["components"] if ident in group["functions"])
        context = task_description([ident], nodes, outgoing, incoming, dependencies, active)
        if task.get("kind") in ("compare_call", "revise_requirement", "review_requirement"):
            call_id = task["call_id"]
            call = calls[call_id]
            context["outgoing"] = {call_id: call}
            context["incoming"] = {}
            context["upstream"] = {}
        context.update(task, component_members=component)
        return context

    def add_call_records(self, state):
        _, _, calls, _, _, _ = self.planned(state)
        for key in state["call_records"].keys() - calls.keys():
            del state["call_records"][key]
        for key, call in calls.items():
            state["call_records"].setdefault(key, {"call": call})

    def next_task(self, state):
        """Rebuild persisted pending work from the current evidence and graph."""
        self.add_call_records(state)
        run = state["run"]
        records = state["function_records"]
        scope, nodes, calls, outgoing, incoming, dependencies = self.planned(state)
        order = [ident for component in scope["components"]
                 for ident in member_order(component["functions"], nodes, outgoing, incoming, dependencies)]
        active = self.active_functions(state)
        audit = self.audits(state, active)
        pending = {}
        repairs = {}
        compares = {}

        def queue(kind, ident, basis, *, call_id=None, finding=None):
            task = self.task(state, kind, ident, basis, call_id=call_id, finding=finding)
            key = task["task_id"]
            if records[ident].get("first_draft_budget", {}).get("stop_reason"):
                return
            if key not in run["settled"]:
                pending[key] = task

        for key, row in audit.items():
            call = calls[key]
            if check := current_check(state["call_records"][key], row):
                finding = check.get("finding")
                if finding and check["status"] != "compatible":
                    target = finding["function_id"]
                    if target in active and finding["kind"] in ("caller_requirement", "callee_draft"):
                        repairs.setdefault(target, []).append((key, check, row))
            elif not (call["kind"] == "internal" and call["callee"] not in active):
                compares[key] = row

        for ident in order:
            if ident not in records:
                continue
            record = records[ident]
            if candidate := record.get("candidate"):
                call_id = candidate.get("call_id")
                if call_id:
                    queue("review_requirement", ident, [candidate, audit.get(call_id)], call_id=call_id)
                else:
                    basis = {key: call_basis(row) for key, row in self.candidate_audits(state, ident, candidate,
                                                                                      active).items()}
                    queue("review_body", ident, [candidate, basis])
            elif record.get("discovery_error") or ident not in run["discovery"]:
                if not record.get("discovery_error"):
                    queue("discover", ident, [nodes[ident], outgoing[ident]])
            elif ident not in active:
                if "rejected" in record:
                    review = record["rejected"]["review"]
                    finding = review.get("finding", {"kind": "callee_draft"})
                    if finding["kind"] == "callee_draft" and record["revisions"] < self.max_revisions:
                        queue("revise_body", ident, record["rejected"], finding=review)
                    elif finding["kind"] == "callee_draft":
                        record["repair_issue"] = {"reason": "The revision limit was reached.", "finding": review}
                else:
                    queue("generate", ident, self.context(state, {"function_id": ident}, active))

        for key, row in compares.items():
            call = calls[key]
            if call["caller"] not in run["discovery"] or (call["kind"] == "internal" and call["callee"] not in run["discovery"]):
                continue
            queue("compare_call", calls[key]["caller"], call_basis(row), call_id=key)

        for ident in order:
            if ident not in active or records[ident].get("candidate"):
                continue
            record = records[ident]
            finding = record.get("body_finding")
            if finding and finding["kind"] == "callee_draft" and record["revisions"] < self.max_revisions:
                queue("revise_body", ident, [active[ident], finding], finding=finding)
            for key, check, row in repairs.get(ident, []):
                if record["revisions"] >= self.max_revisions:
                    record.setdefault("repair_limits", {})[key] = {
                        "reason": "The revision limit was reached.", "finding": check["finding"], "call_id": key}
                    continue
                if check["finding"]["kind"] == "caller_requirement":
                    queue("revise_requirement", ident, [call_basis(row, check), check],
                          call_id=key, finding=check)
                else:
                    queue("revise_body", ident, [active[ident], call_basis(row, check), check],
                          call_id=key, finding=check)

        # Admit one new function at a time so discovery can reorder subsequent work.
        limit = self.stop_after_functions
        if not pending and (limit is None or len(records) < limit):
            ident = next((ident for ident in order if ident not in records), None)
            if ident is not None:
                records[ident] = {"revisions": 0}
                queue("discover", ident, [nodes[ident], outgoing[ident]])
        run["pending"] = pending
        return next(iter(pending.values()), None)

    def candidate_audits(self, state, ident, candidate, active):
        # Initial body review uses the draft's call requirements as premises.
        # Endpoint comparisons are scheduled after the body has been committed.
        if ident not in active and "call_id" not in candidate:
            return {}
        _, _, _, outgoing, _, _ = self.planned(state)
        records = dict(active)
        if "call_id" in candidate:
            call_id = candidate["call_id"]
            draft = active[ident]["draft"]
            rows = [candidate["requirement"] if row["call_id"] == call_id else row
                    for row in draft["call_requirements"]]
            records[ident] = {**active[ident], "draft": {**draft, "call_requirements": rows}}
            keys = [call_id]
        else:
            records[ident] = {**active.get(ident, {}), "draft": candidate["draft"],
                              "body_review": active.get(ident, {}).get("body_review")}
            keys = outgoing[ident]
        return self.audits(state, records, keys)

    def store_check(self, state, key, check, audit):
        if "local_match" in check:
            check = {**check, "local_match_binding": binding(audit, check["local_match"], {})}
        interface = audit["interface_version"]
        if interface and "operation" in interface:
            check = {**check, "contract_lookup": interface["status"]}
            if interface["status"] == "matched":
                check["contract"] = {name: interface[name] for name in ("id", "version", "digest", "operation",
                                                                       "profile")}
        state["call_records"][key].update(check=check, check_basis=call_basis(audit, check))

    def commit_result(self, state, task, result):
        """Accept one report only at its dispatched version, with all derived work."""
        updated = deepcopy(state)
        self.next_task(updated)
        run = updated["run"]
        key = task["task_id"]
        ident, kind = task["function_id"], task["kind"]
        if run["pending"].get(key) != task:
            # A parallel comparison may have changed evidence that this report did not use.
            call_id = task.get("call_id")
            if kind != "compare_call" or result.get("error") or not any(
                    other["kind"] == kind and other["call_id"] == call_id
                    for other in run["pending"].values()):
                return state
            check = result["checks"][call_id]
            current_audit = self.audits(updated, self.active_functions(updated), [call_id])[call_id]
            if call_basis(result["audit"][call_id], check) != call_basis(current_audit, check):
                return state
        record = updated["function_records"][ident]
        outcome = "accepted"
        if kind.startswith("revise_"):
            record["revisions"] += 1
        if error := result.get("error"):
            outcome = "failed"
            if result.get("first_draft_expired"):
                record["first_draft_budget"]["stop_reason"] = error
            record.setdefault("failures", {})[key] = {"kind": kind, "reason": error, "call_id": task.get("call_id")}
            if kind == "discover":
                record["discovery_error"] = error
            elif kind.startswith("review_"):
                record["unaccepted_candidate"] = record.pop("candidate")
            elif kind == "compare_call":
                call_id = task["call_id"]
                audit = self.audits(updated, self.active_functions(updated), [call_id])
                self.store_check(updated, call_id, {"call_id": call_id, "status": "pending", "reason": error,
                                                   "review_state": "failed"}, audit[call_id])
                updated["call_records"][call_id].pop("refresh_after_body_change", None)
        elif kind == "discover":
            self.commit_discovery(updated, ident, result)
        elif kind in ("generate", "revise_body"):
            version = digest(body_content(result["draft"]))
            active = self.active_functions(updated).get(ident)
            same_body = version in record.get("body_versions", [])
            requirements = {row["call_id"]: row for row in result["draft"]["call_requirements"]}
            old_requirements = {row["call_id"]: row for row in active["draft"]["call_requirements"]} if active else {}
            returning_calls = [call_id for call_id, row in requirements.items() if old_requirements.get(call_id) != row
                               and digest(row) in updated["call_records"][call_id].get("requirement_versions", [])]
            if returning_calls or (same_body and (
                    requirements == old_requirements or version != digest(body_content(active["draft"])))):
                outcome = "unchanged_or_repeated"
                record["repair_issue"] = {"reason": "The proposal repeats an effective contract version.",
                                          "finding": task.get("finding"), "candidate": result["draft"],
                                          "repeated_calls": returning_calls}
            else:
                record["candidate"] = {"draft": result["draft"], "kind": kind, "finding": task.get("finding"),
                                       "call_id_trigger": task.get("call_id")}
        elif kind == "revise_requirement":
            outcome = self.commit_requirement_candidate(updated, task, result)
        elif kind == "compare_call":
            call_id = task["call_id"]
            self.store_check(updated, call_id, result["checks"][call_id], result["audit"][call_id])
            updated["call_records"][call_id].pop("refresh_after_body_change", None)
        elif kind == "review_body":
            outcome = self.commit_body_review(updated, ident, result)
        elif kind == "review_requirement":
            outcome = self.commit_requirement_review(updated, ident, result)
        run["settled"][key] = {"task": task, "outcome": outcome, "telemetry": result.get("telemetry", [])}
        self.next_task(updated)
        self.export(updated)
        return updated

    def commit_discovery(self, state, ident, result):
        run = state["run"]
        _, nodes, _, outgoing, _, _ = self.planned(state)
        known = {(call["detail"].get("site_id"), call["callee"]) for call in outgoing[ident].values()
                 if call.get("detail", {}).get("source_kind") in ("direct", "indirect_bound")}
        accepted = []
        for row in result["proposals"]:
            target = nodes.get(row["callee"])
            if (row["caller"] != ident or row["path"] not in self.materials.paths
                    or not row["path"].startswith(self.materials.alias("target", ""))
                    or row["binding_kind"] not in ("direct", "indirect_bound") or not target
                    or target["status"] not in ("definition", "reference_declaration")):
                raise ValueError("discovery proposal has an invalid caller, callee or source binding")
            identity = (row["site_id"], row["callee"])
            if identity in known:
                continue
            edge_id = digest([ident, *identity])
            run["overlay"][edge_id] = {**{k: v for k, v in row.items() if k != "traces"}, "proposal_id": edge_id}
            accepted.append(edge_id)
            known.add(identity)
        run["discovery"][ident] = {"accepted_edges": accepted, "gaps": [{k: v for k, v in gap.items() if k not in ("chain", "traces")} for gap in result["gaps"]],
                                   "sites": result.get("sites", {}),
                                   "function_coverage": result.get("function_coverage", {"status": "unverified"})}
        if accepted and "draft" in state["function_records"].get(ident, {}):
            record = state["function_records"][ident]
            record["graph_changed_draft"] = record.pop("draft")
            record.pop("body_review", None)
            record.pop("candidate", None)
        warnings = run.setdefault("material_warnings", {})
        for warning in result.get("material_warnings", []):
            warnings[digest(warning)] = warning
        run["graph_version"] = digest([run["overlay"], run["discovery"]])

    def commit_requirement_candidate(self, state, task, result):
        ident, key = task["function_id"], task["call_id"]
        caller = state["function_records"][ident]
        record = state["call_records"][key]
        result = result["revision"]
        if result["status"] != "revise":
            record["repair_issue"] = result
            return result["status"]
        version = digest(result["requirement"])
        if version in record.get("requirement_versions", []):
            record["repair_issue"] = {**result, "reason": "The proposal repeats an effective requirement version."}
            return "unchanged_or_repeated"
        caller["candidate"] = {**result, "finding": task["finding"], "base": record["requirement"]}
        return "accepted"

    def store_requirement(self, state, requirement):
        record = state["call_records"][requirement["call_id"]]
        version = digest(requirement)
        versions = record.setdefault("requirement_versions", [])
        if not versions or versions[-1] != version:
            versions.append(version)
            record.pop("repair_issue", None)
        record["requirement"] = requirement

    def commit_body_review(self, state, ident, result):
        record = state["function_records"][ident]
        candidate = record.pop("candidate")
        draft = candidate["draft"]
        review = result["reviews"][ident]
        current = "draft" in record
        changed_calls = [row["call_id"] for row in draft["call_requirements"]
                         if row != state["call_records"][row["call_id"]].get("requirement")]
        new_conflicts = []
        if current:
            conflicts = [key for key, check in result["checks"].items() if check["status"] == "conflict"]
            audits = self.audits(state, self.active_functions(state), conflicts)
            for key in conflicts:
                check = current_check(state["call_records"][key], audits[key])
                if key in changed_calls or not check or check["status"] != "conflict":
                    new_conflicts.append(key)
        if review["status"] == "blocked" or (current and new_conflicts):
            record["rejected"] = {"draft": draft, "review": review, "checks": result["checks"]}
            if current:
                reason = ("The proposal introduces an outgoing call conflict." if new_conflicts else review["reason"])
                record["repair_issue"] = {"reason": reason, "finding": review.get("finding"),
                                          "new_call_conflicts": new_conflicts}
            return "rejected"
        record.update(draft={key: value for key, value in draft.items() if key != "call_requirements"},
                      body_review=checked_body(review))
        if "finding" in review:
            record["body_finding"] = review["finding"]
        else:
            record.pop("body_finding", None)
        version = digest(body_content(draft))
        versions = record.setdefault("body_versions", [])
        if not versions or versions[-1] != version:
            versions.append(version)
        record.pop("repair_issue", None)
        record.pop("rejected", None)
        for requirement in draft["call_requirements"]:
            self.store_requirement(state, requirement)
        if current:
            for key in changed_calls:
                state["call_records"][key]["refresh_after_body_change"] = True
        for key, check in result["checks"].items():
            audit = {**result["audit"][key], "caller_body_review": record["body_review"]}
            if audit["call"]["callee"] == ident:
                audit["callee_body_review"] = record["body_review"]
            self.store_check(state, key, check, audit)
        return "accepted"

    def commit_requirement_review(self, state, ident, result):
        caller = state["function_records"][ident]
        candidate = caller.pop("candidate")
        key = candidate["call_id"]
        check = result["checks"][key]
        review = result["reviews"][ident]
        call = state["call_records"][key]
        if check["status"] != "compatible" or not body_is_preserved(caller["body_review"], review):
            call["repair_issue"] = {"candidate": candidate, "body_review": review, "call_check": check,
                                    "reason": "The proposal did not establish the call and preserve the caller guarantees."}
            if review.get("finding", {}).get("kind") == "callee_draft":
                caller["body_finding"] = review["finding"]
            return "rejected"
        self.store_requirement(state, candidate["requirement"])
        call["requirement_review"] = {"body_review": review, "proposal": candidate}
        previous = caller["body_review"]
        changed = any(previous[field] != review[field] for field in ("status", "open_obligations"))
        if changed or ("evidence" in review and previous.get("evidence") != review["evidence"]):
            caller["body_review"] = checked_body(review)
            if "finding" in review:
                caller["body_finding"] = review["finding"]
            else:
                caller.pop("body_finding", None)
        audit = {**result["audit"][key], "caller_body_review": caller["body_review"]}
        if audit["call"]["callee"] == ident:
            audit["callee_body_review"] = caller["body_review"]
        self.store_check(state, key, check, audit)
        return "accepted"

    def export(self, state):
        """Project canonical records onto the stage-three compatible handoff."""
        scope, nodes, calls, _, _, _ = self.planned(state)
        state["scope"] = scope
        state["calls"] = calls
        run = state["run"]
        state["accepted_edges"] = run["overlay"]
        discovery_gaps = {}
        for caller, result in run["discovery"].items():
            discovery_gaps[caller] = [
                {**gap, "caller": caller, "gap_id": "gap-" + digest([caller, gap])[:24]}
                for gap in result["gaps"] if gap["kind"] in UNRESOLVED_DISCOVERY_KINDS
            ]
        active = self.active_functions(state)
        audits = self.audits(state, active)
        checks = {}
        for key, call in calls.items():
            record = state["call_records"][key]
            check = current_check(record, audits[key]) if key in audits else None
            if check:
                # Older checkpoints represented exchange failures as unknown verdicts.
                failures = state["function_records"].get(call["caller"], {}).get("failures", {})
                failed = (check["status"] == "unknown" and any(
                    item.get("kind") == "compare_call" and item.get("call_id") == key
                    and item["reason"] == check["reason"] for item in failures.values()))
                if failed:
                    check = {**check, "status": "pending", "review_state": "failed"}
                checks[key] = {"review_state": "reviewed", **check}
                continue
            stale = "check" in record
            checks[key] = {"call_id": key, "status": "pending",
                           "review_state": "stale" if stale else "unreviewed",
                           "reason": ("The comparison needs review after its evidence changed." if stale
                                      else "A current comparison is pending or a contract endpoint is unavailable.")}
        state["call_checks"] = checks

        export = {}
        for ident, record in state["function_records"].items():
            active_row = active.get(ident)
            pending = [gap["gap_id"] for gap in discovery_gaps.get(ident, ())]
            if nodes[ident]["status"] == "syntax_fallback":
                pending.append("source analysis used syntax fallback")
            if active_row:
                row = active_row
                status = row["status"]
                reason = row["body_review"]["reason"]
            else:
                row = {"draft": None}
                rejected = record.get("rejected", {}).get("review")
                if rejected:
                    row["body_review"] = checked_body(rejected)
                reason = (record.get("first_draft_budget", {}).get("stop_reason") or record.get("discovery_error")
                          or (rejected or {}).get("reason")
                          or next((item["reason"] for item in record.get("failures", {}).values()
                                   if item["kind"] in ("generate", "review_body", "discover")), None))
                status = "blocked" if rejected else "pending"
                reason = reason or "A current independently reviewed contract is pending."
            coverage = run["discovery"].get(ident, {}).get("function_coverage")
            if coverage is not None:
                row = {**row, "function_coverage": coverage}
            export[ident] = {**row, "status": status, "reason": reason,
                             "unverified_dependencies": pending}
        state["functions"] = export
        citations = set()

        def collect(value):
            if isinstance(value, dict):
                if set(value) == {"path", "start", "end"}:
                    citations.add(value["path"])
                for item in value.values():
                    collect(item)
            elif isinstance(value, list):
                for item in value:
                    collect(item)

        collect([state["function_records"], state["call_records"], run["overlay"], run["discovery"],
                 self.materials.contracts])
        citations.update(self.materials.top_level_spec)
        state["external_materials"] = {
            alias: {"path": str(self.materials.paths[alias]), "sha256": self.materials.digests[alias]}
            for alias in sorted(citations) if alias in self.materials.paths and not alias.startswith("project/")}
        reached = set(scope["reached_ids"])
        stage1_gaps = {digest(call["detail"]) for call in calls.values() if call["kind"] == "unresolved"}
        state["analysis_gaps"] = [gap for gap in self.stage1["graph"]["analysis_gaps"]
                                  if gap["caller"] in reached and digest(gap) in stage1_gaps]
        state["analysis_gaps"].extend(gap for gaps in discovery_gaps.values() for gap in gaps)
        state["analysis_translation_failures"] = [
            row for row in self.stage1["coverage"]["translation_units"] if row["status"] != "parsed"]
        limited = len(export) < len(scope["function_ids"])
        run["not_admitted"] = sorted(set(scope["function_ids"]) - export.keys())
        run["stop_reason"] = ("pending_tasks" if run["pending"] else "function_limit" if limited else "queue_empty")
        partial = (limited or state["analysis_gaps"] or state["analysis_translation_failures"]
                   or any(item["status"] != "approved" or item["unverified_dependencies"]
                          for item in export.values())
                   or any(check["status"] != "compatible" for check in checks.values()))
        state["status"] = "in_progress" if run["pending"] else "partial" if partial else "completed"
