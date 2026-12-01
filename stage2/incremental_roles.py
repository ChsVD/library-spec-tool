"""Execute a single stage-two role with fresh, task-scoped material."""
from . import fm_roles
from .contract_tools import ContractTools, DECISION_GUIDE
from .edge_discovery import discover
from .exchange import (REQUIREMENT_WRITER, ExchangeLimit, exchange,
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
        if prompt != DECISION_GUIDE:
            task_guide = "\n".join(filter(None, (fm_roles.AGENT_GUIDE, task_guide)))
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
            node = nodes[ident]
            loc = node["source"]
            path = materials.alias(node["library"], loc["path"])
            # Use only source actually delivered, including excerpts of long functions.
            fragments = sorted((max(start, loc["line"]), min(end, loc["end_line"]))
                               for start, end, _ in reader.reads.get(path, ())
                               if end >= loc["line"] and start <= loc["end_line"])
            evidence = []
            for start, end in fragments:
                if evidence and start <= evidence[-1]["end"] + 1:
                    evidence[-1]["end"] = max(evidence[-1]["end"], end)
                else:
                    evidence.append({"path": path, "start": start, "end": end})
            draft = fm_roles.writer_report(report, ident, node, evidence)
            return validate_scoped_draft(draft, reader, context, nodes, digest)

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
            extra["call_targets"] = {key: nodes.get(call["callee"], {}).get("name") or
                                     call["detail"].get("name") or call["callee"]
                                     for key, call in context["outgoing"].items()}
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
                extra["builtin_contracts"] = builtin.lookup({"call_ids": list(builtin.calls)}, budget=max_chars // 8)
                builtin.attach(reader, "write" if attempt < 2 else "lookup")
                if feedback:
                    extra["contract_change_feedback"] = feedback[-3:]
            draft, _ = invoke("write", fm_roles.WRITER, reader, finish_writer, audit=audit, extra=extra,
                              task_guide="")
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
        prompt = fm_roles.COMBINED
        if kind == "compare_call":
            prompt = fm_roles.CALL
            audit = scheduler.audits(state, active, [task["call_id"]])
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
                extra["instructions"] = ("Make the body judgment under the candidate's direct call expectations. "
                                         "For each supplied outgoing call, give a separate compatibility verdict.")
                discovery = state["run"]["discovery"].get(ident, {})
                refs = [ref for site in discovery.get("sites", {}).values()
                        if site.get("status") in ("unresolved", "partial") for ref in site.get("evidence", [])]
                for edge_id in discovery.get("accepted_edges", []):
                    edge = state["run"]["overlay"][edge_id]
                    if ident in active or edge.get("binding_kind") == "indirect_bound":
                        refs.extend(edge.get("binding_evidence") or edge.get("evidence", []))
                extra["binding_refs"] = refs
                if ident not in active:
                    prompt = fm_roles.BODY
                    extra["instructions"] = ("Review the caller's own cases and every outgoing demand in drafts. "
                                             "Assume those demands when checking the local implementation; "
                                             "check their necessity, arguments and available resources. "
                                             "The scheduler compares endpoints separately.")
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
        def finish_review(report, reader):
            normalized = fm_roles.review_report(report, drafts, audit)
            return validate_scoped_review(normalized, review_context, drafts, audit, reader)

        reviews, checks, _ = invoke("review", prompt, reader, finish_review, audit=audit, extra=extra,
                                    task_guide="")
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
