"""Bind local call findings to the exact contract evidence reviewed."""
from .schedule import digest


def referenced_calls(match):
    return {item["call_id"] for case in match["cases"]
            for field in ("providers", "obligations") for item in case.get(field, [])
            if "call_id" in item} | set(match.get("gap_calls", []))


def dependent_calls(audit, match):
    """Include potential invalidators between a relied-on operation and its consumer."""
    previous = audit["prior_calls"]
    refs = referenced_calls(match)
    if not refs:
        return refs

    def position(key):
        loc = previous[key]["call"]["location"]
        return loc["line"], loc.get("column") or 0

    positions = [position(key) for key in refs & previous.keys()]
    if positions:
        first = min(positions)
        refs.update(key for key in previous if position(key) >= first)
    return refs


def binding(audit, match, reviews, *, omitted=()):
    fields = ("call", "requirement", "caller_cases", "caller_assumptions", "caller_symbols",
              "callee_cases", "callee_semantics", "interface_version")
    snapshot = {field: audit[field] for field in fields}
    for role in ("caller", "callee"):
        ident = audit["call"][role]
        body = reviews.get(ident, audit.get(f"{role}_body_review"))
        snapshot[f"{role}_body_review"] = (
            {k: body[k] for k in ("status", "reason", "open_obligations")} if body else None)
    provider_ids = dependent_calls(audit, match)
    snapshot["providers"] = {}
    for key in sorted(provider_ids):
        provider = audit["prior_calls"].get(key)
        if provider:
            ident = provider["call"]["callee"]
            body = reviews.get(ident)
            if body:
                provider = {**provider, "body_review": {
                    k: body[k] for k in ("status", "reason", "open_obligations")}}
        snapshot["providers"][key] = provider
    if match["status"] == "conflict":
        omitted = set(omitted)
        for role in ("caller", "callee"):
            if not snapshot[f"{role}_cases"] and not snapshot[f"{role}_body_review"]:
                omitted.add(role)
                if role == "caller" and not snapshot["requirement"]:
                    omitted.add("requirement")
        for role in omitted - {"requirement"}:
            snapshot.pop(f"{role}_cases")
            snapshot.pop(f"{role}_body_review")
            if role == "caller":
                snapshot.pop("caller_assumptions")
                snapshot.pop("caller_symbols")
            else:
                snapshot.pop("callee_semantics")
        if "requirement" in omitted:
            snapshot.pop("requirement")
    return {"digest": digest(snapshot), "omitted": sorted(omitted)}
