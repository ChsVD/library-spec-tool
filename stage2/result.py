"""Read either stage-two handoff and derive compatibility drafts on demand."""
from hashlib import sha256
import json
from pathlib import Path

from .inputs import digest

RESULT_VERSION = 2
CHECKPOINT_VERSION = 2
SPEC_FIELDS = {"signature", "pre_condition", "post_condition"}


def _check_spec(spec, version):
    if (not isinstance(spec, dict) or spec.keys() != SPEC_FIELDS
            or any(not isinstance(item, str) or not item.strip() for item in spec.values())
            or version != digest(spec)):
        raise ValueError("stage-two spec does not match its version")


def _check_record(row):
    if not isinstance(row, dict) or {"candidate", "draft"} & row.keys():
        raise ValueError("invalid stage-two canonical function record")
    if "spec" not in row:
        if {"spec_version", "supplies", "previous_specs", "review", "review_spec_version", "rejected"} & row.keys():
            raise ValueError("stage-two function has spec data without a current spec")
        return
    current = row.get("spec_version")
    _check_spec(row["spec"], current)
    for field in ("supplies", "evidence", "common_needs"):
        if not isinstance(row.get(field), list):
            raise ValueError(f"invalid stage-two function {field}")
    previous = row.get("previous_specs", {})
    if not isinstance(previous, dict) or current in previous:
        raise ValueError("stage-two spec history cannot contain the current spec")
    for version, spec in previous.items():
        _check_spec(spec, version)
    versions = previous.keys() | {current}
    if "review" in row or "review_spec_version" in row:
        version = row.get("review_spec_version")
        if not isinstance(row.get("review"), dict) or not isinstance(version, str) or version not in versions:
            raise ValueError("stage-two review references an unknown spec version")
    active_review = {"approved": {"approved"}, "blocked": {"blocked"},
                     "conditional": {"conditional", "revise"}, "revise_ready": {"revise"}}
    if row.get("status") in active_review:
        if (row.get("review_spec_version") != current
                or row["review"].get("status") not in active_review[row["status"]]):
            raise ValueError("stage-two function disposition does not match its current spec review")
    rejected = row.get("rejected", [])
    if not isinstance(rejected, list) or any(
            not isinstance(item, dict) or item.keys() != {"spec_version", "review"}
            or not isinstance(item.get("spec_version"), str) or item["spec_version"] not in versions
            or not isinstance(item.get("review"), dict) for item in rejected):
        raise ValueError("stage-two rejection references an unknown spec version")


def read_stage2(path):
    """Return the saved result and the digest of the original file bytes."""
    data = Path(path).read_bytes()
    state = json.loads(data)
    version = state.get("schema_version") if isinstance(state, dict) else None
    if type(version) is not int or version not in (1, RESULT_VERSION):
        raise ValueError("expected a stage-two result with schema_version 1 or 2")
    if version == RESULT_VERSION:
        records, functions = state.get("records"), state.get("functions")
        if (not isinstance(records, dict) or not isinstance(functions, dict)
                or functions.keys() - records.keys()
                or state.get("checkpoint_version") != CHECKPOINT_VERSION):
            raise ValueError("invalid stage-two result storage")
        for row in functions.values():
            if not isinstance(row, dict) or {"draft", "spec", "supplies"} & row.keys():
                raise ValueError("stage-two function summary repeats canonical contract data")
        for row in records.values():
            _check_record(row)
    return state, sha256(data).hexdigest()


def function_draft(state, function_id):
    """Return the stage-three draft view of a function's current contract."""
    if state.get("schema_version") != RESULT_VERSION:
        return state["functions"][function_id].get("draft")
    record = state["records"][function_id]
    spec = record.get("spec")
    if spec is None:
        return None
    return {
        "purpose": spec["post_condition"],
        "symbols": spec["signature"],
        "cases": [{"name": "default", "with": spec["signature"], "require": spec["pre_condition"],
                   "ensure": spec["post_condition"]}],
        "assumptions": [],
        "uncovered": [],
        "evidence": record["evidence"],
        "common_needs": record["common_needs"],
        "call_requirements": [
            {"call_id": call_id, **{field: supply[field] for field in ("condition", "available", "needed")}}
            for supply in record["supplies"] for call_id in supply["call_ids"]
        ],
    }
