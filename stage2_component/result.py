"""Component reverse matching and read-only function views for stage three."""
from hashlib import sha256
from pathlib import Path

from stage2.exchange import request
from stage2.inputs import digest
from stage2.reverse import PROMPT, validate


def draft_version(row):
    return digest({"specs": row.get("specs", {}), "supplies": row.get("supplies", [])})


def member_components(state):
    return {ident: cid for cid, row in state["components"].items() for ident in row["members"]}


def call_ids(supply):
    return [supply["call_id"]] if "call_id" in supply else supply["call_ids"]


def validate_checkpoint(state):
    if state.get("schema_version") != 1 or not isinstance(state.get("components"), dict):
        raise ValueError("invalid stage-two component checkpoint")
    members = set()
    for cid, row in state["components"].items():
        ids = row.get("members")
        if (not isinstance(ids, list) or not ids or any(not isinstance(i, str) for i in ids)
                or len(set(ids)) != len(ids) or members.intersection(ids)):
            raise ValueError("invalid or overlapping component membership")
        members.update(ids)
        specs = row.get("specs", {})
        if not isinstance(specs, dict) or specs.keys() - set(ids):
            raise ValueError("component specs must name its members")
        if "specs" in row and (set(specs) != set(ids) or any(
                not isinstance(s, (str, dict)) or not s for s in specs.values())):
            raise ValueError("component draft must contain all member specs")
        if "draft_version" in row and row["draft_version"] != draft_version(row):
            raise ValueError("component draft differs from its version")
        review = row.get("review")
        if review is not None and (not isinstance(review, dict) or review.get("component_id") != cid):
            raise ValueError("review addresses a different component")
    return state


def _sites(graph):
    return {key: site for sites in graph.outgoing.values() for key, site in sites.items()}


def current_review(row, published, incoming=None):
    review = row.get("review")
    for entry in reversed(row.get("reviews", [])):
        if (not entry.get("stale") and entry.get("review") == review and entry.get("draft_version") == draft_version(row)
                and (incoming is None or entry.get("incoming_versions", {}) == incoming)
                and all(published.get(key) == version for key, version in entry.get("incoming_versions", {}).items())):
            return entry
    return None


def lower_only(review):
    if any(review.get(key) for key in ("assumptions", "issues", "feedback", "questions")):
        return False
    return (review.get("reason", "").startswith("仅待下层兑现：")
            or review.get("condition_scope") == "callees" or bool(review.get("dependencies")))


def packet_for(cid, state, graph, materials):
    """Exclude intra-component calls before selecting verified lower specs."""
    owners, sites = member_components(state), _sites(graph)
    pairs, missing = {}, []
    for supply in state["components"][cid].get("supplies", []):
        terms = {key: supply[key] for key in ("condition", "available", "needed")}
        for call_id in call_ids(supply):
            site = sites[call_id]
            if owners.get(site["caller"]) != cid:
                raise ValueError("component supply belongs to another caller")
            target = site.get("callee")
            child_id = owners.get(target)
            if child_id == cid:
                continue
            child = state["components"].get(child_id, {})
            verified = None
            if child.get("final_status") == "approved":
                verified = child.get("specs", {}).get(target)
            elif site.get("kind") == "reuse" and target in getattr(materials, "contracts", {}):
                verified = {"contract": materials.read(**materials.contracts[target])["text"]}
            if verified is None:
                missing.append(call_id)
                continue
            key = digest({"callee": target, "supply": terms, "verified_spec": verified})
            pairs.setdefault(key, {"supply": terms, "verified_spec": verified})
    return {"pairs": list(pairs.values())}, sorted(set(missing))


def reflect(state, graph, materials, model_factory, *, timeout, on_checkpoint=None):
    """Ground component guarantees bottom up, caching semantic inputs for resume."""
    rows, owners, sites = state["components"], member_components(state), _sites(graph)
    published = {call_id: digest({key: supply[key] for key in ("condition", "available", "needed")})
                 for row in rows.values() for supply in row.get("supplies", []) for call_id in call_ids(supply)}
    pending = []
    for cid, row in rows.items():
        review = row.get("review") or {}
        incoming = {key: published[key] for key, site in sites.items() if key in published
                    and owners.get(site.get("callee")) == cid and owners.get(site["caller"]) != cid}
        entry = current_review(row, published, incoming)
        row["final_status"] = row.get("status", "pending")
        row["final_reason"] = row.get("reason") or review.get("reason", "")
        row.pop("current_reverse_id", None)
        if row["final_status"] not in ("approved", "conditional"):
            continue
        if not entry or review.get("status") not in ("approved", "conditional"):
            row.update(final_status="conditional", final_reason="缺少与当前组稿及入口供需一致的审核。")
            continue
        external = []
        for supply in row.get("supplies", []):
            for call_id in call_ids(supply):
                site = sites[call_id]
                if owners.get(site["caller"]) != cid:
                    raise ValueError("component supply belongs to another caller")
                if owners.get(site.get("callee")) != cid:
                    external.append(call_id)
        conditional = (row.get("status") == "conditional" or review["status"] == "conditional"
                       or any(review.get(key) for key in ("assumptions", "issues", "dependencies")))
        can_discharge = not conditional or lower_only(review)
        if conditional:
            row["final_status"] = "conditional"
        # A current forward approval already establishes the group. Reverse
        # matching can discharge explicitly attributed lower-only conditions;
        # it cannot reopen approvals or remove unrelated assumptions.
        if external and conditional and can_discharge:
            row.update(final_status="conditional", final_reason=row["final_reason"] or "等待跨组供需匹配。")
            pending.append((cid, can_discharge, entry))
    # Cached approvals are independently grounded again. Missing lower evidence
    # and failed matches cannot unlock an ancestor.
    while pending:
        progressed, remaining = False, []
        for cid, can_discharge, entry in pending:
            row = rows[cid]
            packet, missing = packet_for(cid, state, graph, materials)
            if missing:
                row["final_reason"] = (row.get("review", {}).get("reason", "")
                                       + " 尚无已验证的直接下层规约：" + "、".join(missing))
                remaining.append((cid, can_discharge, entry))
                continue
            fingerprint = digest({"packet": packet, "draft_version": draft_version(row), "review": entry})
            history = row.setdefault("reverse_reviews", {})
            cached = history.get(fingerprint)
            if cached is None:
                value, telemetry = request(model_factory("reverse", cid), PROMPT, packet, materials, validate,
                                           timeout=timeout, allowed_paths=set(), allow_material_tools=False)
                cached = {"review": value, "inputs_sha256": fingerprint, "telemetry": telemetry}
                history[fingerprint] = cached
            row["current_reverse_id"] = fingerprint
            if cached["review"]["status"] == "approved" and can_discharge:
                row.update(final_status="approved", final_reason="跨组下层的已验证规约满足全部供需。")
            elif cached["review"]["status"] != "approved":
                row["final_reason"] = cached["review"]["reason"]
            if on_checkpoint:
                on_checkpoint()
            progressed = True
        if not progressed:
            break
        pending = remaining
    return state


def project_functions(state, graph=None):
    """Derived summaries contain group verdicts, never duplicate member bodies."""
    sites = _sites(graph) if graph is not None else state.get("calls", {})
    functions = {}
    for cid, row in state["components"].items():
        review = row.get("review") or {}
        status = row.get("final_status", row.get("status", "pending"))
        reason = row.get("final_reason") or row.get("reason") or review.get("reason", "等待分量规约交付。")
        dependencies = [call_id for supply in row.get("supplies", []) for call_id in call_ids(supply)
                        if sites.get(call_id, {}).get("caller") in row["members"]
                        and sites.get(call_id, {}).get("callee") not in row["members"]]
        for ident in row["members"]:
            functions[ident] = {"component_id": cid, "component_status": status, "status": status,
                                "reason": reason, "body_review": review,
                                "unverified_dependencies": dependencies if status != "approved" else []}
    state["functions"] = functions
    state["formal_call_validation"] = "not_run"
    return state


def function_draft(state, function_id):
    cid = member_components(state)[function_id]
    row = state["components"][cid]
    spec = row.get("specs", {}).get(function_id)
    if spec is None:
        return None
    if isinstance(spec, str):
        spec = {"signature": function_id, "pre_condition": "见成员规约正文。", "post_condition": spec}
    signature = spec.get("signature", spec.get("symbols", function_id))
    body = spec.get("post_condition", spec.get("purpose", ""))
    review = row.get("review") or {}
    assumptions = list(spec.get("assumptions", []))
    status = row.get("final_status", row.get("status"))
    if status != "approved":
        assumptions.extend(review.get("assumptions", []))
        assumptions.append({"clause": row.get("final_reason") or row.get("reason") or review.get("reason")
                            or "组规约的必要保障尚未验证。", "source": "stage2_component_review"})
    calls = state.get("calls", {})
    # Shared needs are group work. Use a stable primary member as the stage-three
    # intake owner rather than manufacturing one copy for every SCC member.
    needs = spec.get("common_needs")
    if needs is None:
        needs = []
        for need in row.get("common_needs", []):
            explicit_owner = need.get("function_id")
            owner = explicit_owner if explicit_owner in row["members"] else row["members"][0]
            if owner == function_id:
                needs.append({**need, "component_id": cid, "primary_function_id": owner,
                              "owner_scope": "member" if explicit_owner in row["members"] else "component"})
    return {"purpose": body, "symbols": signature,
            "cases": spec.get("cases", [{"name": "default", "with": signature,
                                          "require": spec.get("pre_condition", "见成员规约正文。"), "ensure": body}]),
            "assumptions": assumptions, "uncovered": spec.get("uncovered", []),
            "evidence": spec.get("evidence", row.get("evidence", row.get("material_references", []))),
            "common_needs": needs,
            "call_requirements": [{"call_id": call_id, **{key: supply[key] for key in ("condition", "available", "needed")}}
                                  for supply in row.get("supplies", []) for call_id in call_ids(supply)
                                  if calls.get(call_id, {}).get("caller") == function_id],
            "component_id": cid, "component_status": status, "component_review": review}


def load_bound_graph(state, checkpoint_path, stage1_result=None):
    """Verify both bindings; rebuild exclusively from frozen discovery metadata."""
    from stage1.result import read_stage1
    from stage2.graph import WorkGraph
    from stage2.inputs import SnapshotPaths
    from stage2.result import read_checkpoint
    base = Path(checkpoint_path).resolve().parent
    frozen_path = (base / state["frozen_source"]).resolve(strict=True)
    if sha256(frozen_path.read_bytes()).hexdigest() != state["frozen_sha256"]:
        raise ValueError("frozen checkpoint differs from component binding")
    frozen, _ = read_checkpoint(frozen_path)
    if frozen.get("implementation") != "stage2":
        raise ValueError("component input must bind a historical stage-two checkpoint")
    path = (Path(stage1_result) if stage1_result is not None else base / state["stage1_result"]).resolve(strict=True)
    baseline, fingerprint = read_stage1(path, expected_sha256=state["identity"]["stage1_sha256"])
    if frozen["identity"]["stage1_sha256"] != fingerprint:
        raise ValueError("frozen checkpoint binds a different stage-one snapshot")
    graph = WorkGraph.from_records(baseline, SnapshotPaths(baseline), frozen["records"])
    graph.check_frozen(frozen["run"])
    if state.get("graph_sha256", frozen["run"]["graph_sha256"]) != frozen["run"]["graph_sha256"]:
        raise ValueError("component graph differs from frozen checkpoint")
    for cid, row in state["components"].items():
        if set(row["members"]) != set(graph.groups.get(cid, [])):
            raise ValueError("component membership differs from frozen graph")
    if set(member_components(state)) != set(frozen["records"]):
        raise ValueError("component scope differs from frozen checkpoint")
    state.update(graph.fields())
    for field in ("external_materials", "analysis_translation_failures"):
        if field in frozen:
            state[field] = frozen[field]
    project_functions(state, graph)
    return path, baseline, fingerprint
