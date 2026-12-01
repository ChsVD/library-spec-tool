"""FM-Agent software spec/info and implication review adapted to stage-two records.

Based on src/incremental_reasoner.py, src/specification/profile.py, md/workflow_spec_step4_batch.md and
src/prompts.py at FM-Agent c552cd5ef25bd096178c7b06d3645dc3fd1e376e.
The adaptation exchanges objects in memory and preserves call-site identities.
See FM-Agent-LICENSE for the upstream license.
"""

from pathlib import Path


AGENT_GUIDE = Path(__file__).with_name("AGENTS.md").read_text(encoding="utf-8")

WRITER = """Write the current C function's behavioral specification in Chinese.
Use the top-level promise and the earlier callers' specifications and expectations for this function.
Use the configured source to say what the function guarantees. Include failures and ownership where relevant.
Write one spec for the function and one expectation for each direct call site. Use a governing rule
across cases with the same behavior. You may distinguish genuinely different behaviors in the text.
For each outgoing call_id describe what is supplied and what the caller needs upon return.
Return finish with report {"spec":{"signature":"...","pre_condition":"...","post_condition":"..."},
"info":{"callees":[{"call_id":"...","condition":"when reached","pre_condition":"...",
"post_condition":"..."}]}}. If useful, spec may include named cases (name,with,require,ensure),
assumptions, uncovered or common_needs. For revisions retain obligations unaffected by the finding.
Use the supplied builtin_contracts where relevant. Missing knowledge can be stated explicitly."""

VERDICT = """Return finish with a short Chinese report {"verdict":"MATCH|MISMATCH|UNKNOWN","reason":"..."}.
For MISMATCH describe a concrete counterexample and the offending statement or clause in the reason.
For UNKNOWN say precisely which premise or guarantee is missing. For MATCH a brief reason suffices."""

BODY_RULES = """For each case, consider only inputs, resources and configurations permitted by the
function's preconditions and assumptions. At each direct call, check that the implementation can
supply the stated resources and use the draft's stated callee expectation as the premise. Consider
every behavior that expectation allows, including both success and failure when allowed. Follow each
through this function and judge its public postcondition. An allowed failure with correct handling
is not a violation. A counterexample must obey both the function preconditions and the proposed
callee expectations. If a needed configuration or environment fact is undetermined, identify that
fact as UNKNOWN; changing a premise outside the stated case does not demonstrate a violation.
Actual callee compatibility is a separate judgment.
"""

CALL_RULES = """For this call, compare the resources available on its actual path with the callee's
precondition, then compare the callee's public postcondition with what the caller actually needs.
A callee's expectation of its own children is not a public guarantee. An attempted operation may
fail; success need not be guaranteed if subsequent code checks the result and handles failure or
otherwise proceeds without relying on success. If later code relies on a result, resource or state
from an earlier call, distinguish the evidence establishing it from a mere earlier attempt.
Record prior_call_dependencies as the exact earlier call IDs whose result or state this verdict
uses, including a missing prior guarantee that prevents a verdict. Use [] when none are used;
visibility, source order and a checked or irrelevant attempt alone do not establish a dependency.
If a needed prior guarantee remains open, leave it open. Classify an undetermined environmental or
configuration premise as UNKNOWN. Use MISMATCH only with a concrete reachable call consistent with
the established configuration and applicable caller premises that violates the callee precondition
or needs a result the callee contract permits it not to supply. Start with the contracts and call
site. Read more source only to settle a specific fact that could change the verdict.
"""

BODY = BODY_RULES + VERDICT

CALL = CALL_RULES + VERDICT + """Also include "prior_call_dependencies":[...] in the report."""

COMBINED = """Give independent judgments about the candidate body and each supplied call.
For a changed demand check whether the original caller guarantees are preserved.
""" + BODY_RULES + CALL_RULES + """
For each judgment use MATCH, MISMATCH or UNKNOWN, with a brief Chinese reason; explain the concrete
counterexample or missing premise when applicable. Return finish with report
{"body":{"verdict":"...","reason":"..."},"calls":{"<call_id>":{"verdict":"...","reason":"...",
"prior_call_dependencies":[...]}}}."""


def _normalize_spec_dict(spec):
    """Keep only fields supported by a .spec.json sidecar."""
    return {
        "signature": spec.get("signature", ""),
        "pre_condition": spec.get("pre_condition", ""),
        "post_condition": spec.get("post_condition", ""),
    }


def writer_report(report, ident, node, evidence):
    """Translate the software spec/info artifacts into the existing QCP delivery format."""
    if not isinstance(report, dict):
        raise ValueError("expected a report object")
    if "functions" in report:
        return report
    spec = report.get("spec", {})
    info = report.get("info", {})
    if not isinstance(spec, dict) or not isinstance(info, dict):
        raise ValueError("spec and info must be objects")
    terms = _normalize_spec_dict(spec)
    signature = terms["signature"] or node["name"]
    cases = spec.get("cases") or [{"name": "default", "with": signature,
                                  "require": terms["pre_condition"], "ensure": terms["post_condition"]}]
    calls = [{"call_id": item["call_id"], "condition": item.get("condition") or "到达该调用点",
              "available": item.get("pre_condition"), "needed": item.get("post_condition")}
             for item in info["callees"]]
    row = {"function_id": ident, "purpose": spec.get("purpose") or spec.get("post_condition"),
           "symbols": signature, "cases": cases, "assumptions": spec.get("assumptions", []),
           "uncovered": spec.get("uncovered", []), "common_needs": spec.get("common_needs", []),
           "evidence": evidence, "call_requirements": calls}
    return {"functions": [row], "edge_proposals": []}


def review_row(report, key, draft=None):
    if not isinstance(report, dict):
        raise ValueError("expected a verdict object")
    verdict = str(report.get("verdict", "")).upper()
    if verdict not in ("MATCH", "MISMATCH", "UNKNOWN"):
        raise ValueError("expected MATCH, MISMATCH or UNKNOWN")
    reason = report.get("reason") or ("符合规约" if verdict == "MATCH" else "")
    for field in ("counterexample", "offending_statements"):
        if report.get(field):
            reason += "\n" + report[field]
    optional = {field: report[field] for field in ("evidence", "finding") if field in report}
    if draft is None:
        return {**optional, "call_id": key, "status": {"MATCH":"compatible", "MISMATCH":"conflict",
                                         "UNKNOWN":"unknown"}[verdict], "reason": reason,
                "prior_call_dependencies": report.get("prior_call_dependencies")}
    row = {**optional, "function_id": key, "status": {"MATCH":"approved", "MISMATCH":"blocked",
                                          "UNKNOWN":"conditional"}[verdict], "reason": reason,
           "open_obligations": []}
    if verdict == "UNKNOWN":
        affected = report.get("case")
        for case in draft["cases"]:
            if affected is None or case["name"] == affected:
                row["open_obligations"].append({"case": case["name"], "guarantee": case["ensure"], "missing": reason})
    return row


def review_report(report, drafts, audit):
    if not isinstance(report, dict):
        raise ValueError("expected a report object")
    if "functions" in report:
        return report
    if drafts and ("body" in report or audit):
        body, calls = report["body"], report["calls"]
    elif drafts:
        body, calls = report, {}
    else:
        body, calls = None, {next(iter(audit)): report}
    return {"functions": [review_row(body, ident, draft) for ident, draft in drafts.items()],
            "call_checks": [review_row(value, key) for key, value in calls.items()], "edge_reviews": []}
