"""Execute a single stage-two role with fresh, task-scoped material."""
from .contract_tools import ContractTools, DECISION_GUIDE, WRITE_GUIDE
from .edge_discovery import discover
from .exchange import (BODY_REVIEWER, CALL_REVIEWER, REQUIREMENT_WRITER, SCOPED_REVIEWER, SCOPED_WRITER, ExchangeLimit, exchange,
                       validate_requirement_revision, validate_scoped_draft, validate_scoped_review)
from .materials import MaterialReadError
from .packets import ContractContext, build_packet
from .schedule import digest


def execute(task, state, scheduler, factory, guide, timeout, max_chars):
    materials = scheduler.materials
    _, nodes, _, _, _, _ = scheduler.planned(state)
    ident, kind = task["function_id"], task["kind"]
    active = scheduler.active_functions(state)
    context = scheduler.context(state, task, active)
    record = state["function_records"][ident]
    telemetry = []

    def invoke(role, prompt, reader, validator, *, audit=None, extra=None, task_guide=guide):
        try:
            data = build_packet(context, max_chars, materials=materials, reader=reader, nodes=nodes,
                                audit=audit, extra=extra, prompt=prompt, guide=task_guide, role=role)
            if kind == "generate" and role == "write" and (context["incoming"] or context["outgoing"]):
                def lookup_existing(action):
                    if not hasattr(reader, "scoped_contract_context"):
                        rows = scheduler.audits(state, active, context["outgoing"].keys() | context["incoming"].keys())
                        reader.scoped_contract_context = ContractContext(rows, reader)
                    return reader.scoped_contract_context.query(action)
                reader.contract_actions = {**getattr(reader, "contract_actions", {}),
                                           "get_contract_context": lookup_existing}
            return exchange(factory(role, ident), prompt, {"guide": task_guide, "data": data}, reader,
                            validator, timeout=timeout, max_chars=max_chars)
        finally:
            if stats := getattr(reader, "exchange_stats", None):
                telemetry.append({"role": role, **stats})

    def body_writer():
        builtin = ContractTools(context, nodes, materials)
        feedback = []

        def finish_writer(report, reader):
            if builtin.calls:
                builtin.require_lookups()
            return validate_scoped_draft(report, reader, context, nodes, digest)

        def review_proposals():
            waiting = [item for item in builtin.proposals.values() if item["status"] == "pending"]
            if waiting:
                inspector = materials.reader()
                builtin.attach(inspector, "contract_review")
                invoke("review", DECISION_GUIDE, inspector, builtin.finish_decisions,
                       extra={"proposals": waiting}, task_guide="")
            feedback.extend(builtin.feedback(item) for item in builtin.proposals.values())
            builtin.proposals.clear()

        extra = {"allowed_changes": ["body", "outgoing_requirements", "common_needs"]}
        if kind == "generate":
            extra["instructions"] = ("Use top-level promises and upstream demands as the starting point. "
                                     "Use the writing guide for expressing clauses. Its proof and interface "
                                     "validation steps apply later. Finish once local cases and outgoing "
                                     "demands are specified; missing callee drafts need no search. Use writing_source expanded_line as "
                                     "configured line evidence. Candidate definitions alone do not establish "
                                     "the active branch. State the affected unknown if evidence is missing.")
        if kind == "revise_body":
            extra.update(previous_drafts={ident: (active[ident]["draft"] if ident in active
                                                  else record["rejected"]["draft"])},
                         findings=task["finding"],
                         instructions="Compare every outgoing requirement with the proposed body. "
                                      "Preserve applicable top-level requirements and unaltered obligations.")
            if task.get("call_id"):
                extra["trigger_call_id"] = task["call_id"]
        keys = sorted(context["outgoing"].keys() | context["incoming"].keys())
        if builtin.calls:
            extra["builtin_calls"] = builtin.calls
            history = [item for item in builtin.log.data["events"] if item["calls"].keys() <= builtin.calls.keys()]
            builtin.proposals = {item["proposal_id"]: item for item in history if item["status"] == "pending"}
            feedback.extend(builtin.feedback(item) for item in history if item["status"] != "pending")
            review_proposals()
        audit = scheduler.audits(state, active, keys) if kind != "generate" else {}
        for attempt in range(3):
            reader = materials.reader()
            if builtin.calls:
                builtin.looked_up.clear()
                builtin.attach(reader, "write" if attempt < 2 else "lookup")
                if feedback:
                    extra["contract_change_feedback"] = feedback[-3:]
            draft, _ = invoke("write", SCOPED_WRITER, reader, finish_writer, audit=audit, extra=extra,
                              task_guide=guide + ("\n" + WRITE_GUIDE if builtin.calls else ""))
            if not builtin.proposals:
                return {"draft": draft[ident]}
            review_proposals()
            audit = scheduler.audits(state, active, keys) if kind != "generate" else {}

        return {"draft": draft[ident]}

    def write_requirement():
        key = task["call_id"]
        original = state["call_records"][key]["requirement"]
        draft = active[ident]["draft"]
        extra = {"allowed_changes": ["condition", "available", "needed"], "previous_drafts": {ident: draft},
                 "original_requirement": original, "finding": task["finding"]}
        audit = scheduler.audits(state, active, [key])
        reader = materials.reader()
        builtin = ContractTools(context, nodes, materials)
        if builtin.calls and audit:
            extra["builtin_contracts"] = builtin.pin(audit)
            builtin.attach(reader, "pinned")
        revision = invoke("write", REQUIREMENT_WRITER, reader,
                          lambda report, reader: validate_requirement_revision(
                              report, reader, call_id=key, original=original, draft=draft), audit=audit, extra=extra)
        return {"revision": revision}

    def review_task():
        reader = materials.reader()
        drafts = {}
        extra = {"allowed_changes": [], "edge_proposals": {}}
        prompt = SCOPED_REVIEWER
        if kind == "compare_call":
            prompt = CALL_REVIEWER
            audit = scheduler.audits(state, active, [task["call_id"]])
            extra["instructions"] = ("Compare only the supplied call. Return functions:[] and edge_reviews:[]. "
                                     "Judge the actual caller case, the path and both sides of the contract. "
                                     "Identify a repairable requirement or body error only with evidence.")
        else:
            candidate = record["candidate"]
            audit = scheduler.candidate_audits(state, ident, candidate, active)
            if kind == "review_requirement":
                original = active[ident]["draft"]
                rows = [candidate["requirement"] if row["call_id"] == task["call_id"] else row
                        for row in original["call_requirements"]]
                drafts[ident] = {**original, "call_requirements": rows}
                extra.update(previous_drafts={ident: original}, proposed_requirement=candidate,
                             instructions="Independently reverify the unchanged caller With/Require/Ensure "
                                          "against the proposed requirement on the selected call. Report any "
                                          "case or guarantee that ceases to hold. Review only that call.")
            else:
                drafts[ident] = candidate["draft"]
                extra["instructions"] = ("Independently review the body and compare every supplied outgoing "
                                         "requirement against its actual caller case and the available callee "
                                         "contract. Leave missing evidence and implementation conflicts visible.")
                discovery = state["run"]["discovery"].get(ident, {})
                refs = [ref for site in discovery.get("sites", {}).values()
                        if site.get("status") in ("unresolved", "partial") for ref in site.get("evidence", [])]
                for edge_id in discovery.get("accepted_edges", []):
                    edge = state["run"]["overlay"][edge_id]
                    if ident in active or edge.get("binding_kind") == "indirect_bound":
                        refs.extend(edge.get("binding_evidence") or edge.get("evidence", []))
                extra["binding_refs"] = refs
                if ident not in active:
                    prompt = BODY_REVIEWER
                    extra["instructions"] = ("Review the caller's own cases and every outgoing demand in drafts. "
                                             "Assume those demands when checking the local implementation; "
                                             "check their necessity, arguments and available resources. "
                                             "Return call_checks:[]; the scheduler compares endpoints separately.")
                if ident in active:
                    extra["previous_drafts"] = {ident: active[ident]["draft"]}
                if candidate.get("finding"):
                    extra["finding"] = candidate["finding"]
        extra["drafts"] = drafts
        extra["review_functions"] = list(drafts)
        builtin = ContractTools(context, nodes, materials)
        if builtin.calls and audit:
            extra["builtin_contracts"] = builtin.pin(audit)
            builtin.attach(reader, "pinned")
        review_context = {**context, "members": list(drafts)}
        reviews, checks, _ = invoke("review", prompt, reader,
                                    lambda report, r: validate_scoped_review(report, review_context, drafts,
                                                                             audit, r), audit=audit, extra=extra,
                                     task_guide="" if prompt in (BODY_REVIEWER, CALL_REVIEWER) else guide)
        return {"reviews": reviews, "checks": checks, "audit": audit}

    try:
        if kind == "discover":
            result = discover(context, nodes, materials, factory, "", timeout, max_chars)
        elif kind in ("generate", "revise_body"):
            result = body_writer()
        elif kind == "revise_requirement":
            result = write_requirement()
        else:
            result = review_task()
    except (ExchangeLimit, MaterialReadError) as exc:
        result = {"error": str(exc)}
    return {**result, "telemetry": result.get("telemetry", []) + telemetry}
