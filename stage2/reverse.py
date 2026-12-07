"""Semantic matching of direct lower supplies to grounded, verified specs.

No caller implementation, caller spec, forward reason, upper use, or transitive
supply is ever sent to this role. Forward attribution is checked locally.
"""
from collections import defaultdict, deque

from .exchange import request
from .inputs import digest
from .result import current_review, lower_only_condition, published_versions, resolve_statuses, valid_review

PROMPT = """你负责反向审核。输入仅有当前函数对直接 callee 的供需，以及这些 callee 已验证的 spec。
正向审核已确认当前实现在列明的假设下兑现其承诺。不要重审源码或索取当前函数的规约、上层用法。
对每组配对按实际适用条件核对：供需中的 condition 和 available 是否满足 callee spec 的前提；
在此前提下，callee spec 的公开保证是否覆盖 needed。语义相同即可，不以字面相同判断。
callee 自己对更下层的需求不能充当它的公开保证。只使用交付的这两类材料，不补读。
全部覆盖交 {"status":"approved"}；任一必要保障未覆盖交 {"status":"conditional","reason":"具体缺失的前提或保证"}。
这仅是直接下层供需的匹配结论，不能消除调用者可能存在的其他假设。
"""


def packet_for(ident, graph, records, materials):
    """Pair call relations locally and merge identical uses of the same callee."""
    groups = {}
    missing = []
    row = records[ident]
    for supply in row.get("supplies", []):
        terms = {key: supply[key] for key in ("condition", "available", "needed")}
        for call_id in supply["call_ids"]:
            site = graph.outgoing[ident][call_id]
            target = site.get("callee")
            child = records.get(target, {})
            verified = None
            if child.get("final_status") == "approved" and child.get("spec"):
                verified = child["spec"]
            elif site.get("kind") == "reuse" and target in getattr(materials, "contracts", {}):
                ref = materials.contracts[target]
                verified = {"contract": materials.read(**ref)["text"]}
            if verified is None:
                missing.append(call_id)
                continue
            key = digest({"callee": target, "supply": terms, "verified_spec": verified})
            groups.setdefault(key, {"supply": terms, "verified_spec": verified})
    return {"pairs": list(groups.values())}, sorted(missing)


def validate(report, delivered):
    if not isinstance(report, dict):
        raise ValueError("reverse report must be an object")
    status = report.get("status")
    if status == "approved" and report.keys() == {"status"}:
        return report
    if (status == "conditional" and report.keys() == {"status", "reason"}
            and isinstance(report["reason"], str) and report["reason"].strip()):
        return report
    raise ValueError("reverse report requires approved, or conditional with a nonempty reason")


def reflect(state, graph, materials, factory, *, timeout, on_checkpoint=None, on_action=None):
    """Ground bottom-up, caching each actual semantic input for atomic restart.

    Unsupported cycles remain conditional. Cached approvals are reconsidered
    only after their lower specs have independently become verified this run.
    """
    records = state["records"]
    published = published_versions(records)
    resolve_statuses(state, graph, published=published)
    entries = {}
    for ident, row in records.items():
        if (row.get("final_status") != "conditional" or row.get("status") not in ("conditional", "approved")
                or not lower_only_condition(row) or not row.get("supplies")):
            continue
        entry = valid_review(row, records, published=published)
        if entry and entry["review"].get("status") in ("approved", "conditional"):
            entries[ident] = entry

    # Grounded worklist: visit a caller only after every necessary child has
    # independently become verified. Cycles without a ground never enter it.
    waiting, parents, unavailable = {}, defaultdict(set), set()
    for ident in entries:
        needed, missing_calls = set(), []
        for supply in records[ident]["supplies"]:
            for call_id in supply["call_ids"]:
                site = graph.outgoing[ident][call_id]
                target = site.get("callee")
                if records.get(target, {}).get("final_status") == "approved":
                    continue
                if site.get("kind") == "reuse" and target in getattr(materials, "contracts", {}):
                    continue
                missing_calls.append(call_id)
                if target in entries:
                    needed.add(target)
                    parents[target].add(ident)
                else:
                    unavailable.add(ident)
        waiting[ident] = needed
        if missing_calls:
            records[ident]["final_reason"] = ((current_review(records[ident]) or {}).get("reason", "")
                + " 尚无已验证的直接下层规约：" + "、".join(sorted(missing_calls)))
    ready = deque(ident for ident, required in waiting.items() if not required and ident not in unavailable)
    while ready:
        ident = ready.popleft()
        row, entry = records[ident], entries[ident]
        packet, missing = packet_for(ident, graph, records, materials)
        if missing:
            continue
        fingerprint = digest({"packet": packet, "spec_version": row.get("spec_version"),
                              "review_id": row.get("current_review_id"),
                              "incoming_versions": entry["incoming_versions"],
                              "outgoing_versions": row.get("published_supplies", {})})
        history = row.setdefault("reverse_reviews", {})
        cached = history.get(fingerprint)
        fresh = cached is None
        if fresh:
            value, telemetry = request(factory("reverse", ident), PROMPT, packet, materials, validate,
                                       timeout=timeout, allowed_paths=set(), on_action=on_action,
                                       allow_material_tools=False)
            cached = {"review": value, "inputs_sha256": fingerprint, "telemetry": telemetry}
            history[fingerprint] = cached
        review = cached["review"]
        row["current_reverse_id"] = fingerprint
        if review["status"] == "approved":
            row.update(final_status="approved", final_reason="直接下层的已验证规约满足全部供需。")
            for parent in parents[ident]:
                waiting[parent].discard(ident)
                if not waiting[parent] and parent not in unavailable:
                    ready.append(parent)
        else:
            row["final_reason"] = review["reason"]
        if on_checkpoint and fresh:
            on_checkpoint()
    return state
