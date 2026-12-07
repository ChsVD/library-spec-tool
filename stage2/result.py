"""Read either stage-two handoff and derive compatibility drafts on demand."""
from hashlib import sha256
import json
from pathlib import Path

from stage1.result import read_stage1

from .graph import WorkGraph
from .inputs import SnapshotPaths, digest

RESULT_VERSION = 4
CHECKPOINT_VERSION = 4
SPEC_FIELDS = {"signature", "pre_condition", "post_condition"}


def save_review(row, review, inputs_sha256, *, incoming_versions, outgoing_versions, material_refs):
    history = row.setdefault("reviews", {})
    ident = f"review-{len(history) + 1}"
    history[ident] = {"review": review, "inputs_sha256": inputs_sha256,
                      "spec_version": row["spec_version"], "incoming_versions": dict(incoming_versions),
                      "outgoing_versions": dict(outgoing_versions), "material_refs": list(material_refs)}
    row["current_review_id"] = ident
    return ident


def pack_checkpoint(state):
    """Write each supply text once while preserving grouping and call order."""
    records = {}
    for ident, row in state["records"].items():
        if "supplies" not in row:
            records[ident] = row
            continue
        grouped = []
        for item in row["supplies"]:
            terms = {k: item[k] for k in ("condition", "available", "needed")}
            grouped.append({"version": digest(terms), "call_ids": item["call_ids"]})
        records[ident] = {**row, "supplies": grouped}
    return {**state, "records": records}


def current_review(row):
    if "current_review_id" in row:
        return row["reviews"][row["current_review_id"]]["review"]
    return row.get("review")


def restore_function_views(state):
    if state.get("schema_version") == 4:
        for ident, summary in state["functions"].items():
            review = current_review(state["records"][ident])
            summary["body_review"] = review
            summary.setdefault("reason", review.get("reason", "审核通过。") if review else "等待函数规约交付。")
    return state


def require_finished(state):
    if state.get("implementation") == "stage2_component" and state.get("run", {}).get("phase") != "done":
        raise ValueError("stage two must finish component review and reverse analysis before stage three")
    if state.get("schema_version") == 4 and state["run"]["phase"] != "done":
        raise ValueError("stage two must finish feedback and reverse analysis before stage three")


def published_versions(records):
    return {key: version for item in records.values()
            for key, version in item.get("published_supplies", {}).items()}


def valid_review(row, records, *, published=None):
    entry = row.get("reviews", {}).get(row.get("current_review_id"))
    if published is None:
        published = published_versions(records)
    if (not entry or entry["spec_version"] != row.get("spec_version")
            or any(published.get(key) != version for key, version in entry["incoming_versions"].items())
            or entry.get("outgoing_versions", {}) != row.get("published_supplies", {})):
        return None
    return entry


def resolve_statuses(state, graph, *, published=None):
    """Initialize conservative dispositions; semantic reverse review lives in reverse.py.

    A dependency graph or a callee's local verdict is never itself a semantic
    proof that its preconditions and promises match a caller's particular use.
    """
    records = state["records"]
    if published is None:
        published = published_versions(records)
    for ident, row in records.items():
        status = row.get("status", "pending")
        row["final_status"] = status
        row.pop("final_reason", None)
        if status not in ("approved", "conditional"):
            continue
        entry = valid_review(row, records, published=published)
        if not entry:
            row.update(final_status="conditional", final_reason="缺少与当前规约及供需一致的审核。")
            continue
        review = entry["review"]
        if review.get("status") not in ("approved", "conditional"):
            row.update(final_status="conditional", final_reason="当前稿尚未通过正向审核。")
        elif (review.get("dependencies") or review.get("assumptions")
              or any(g.get("status") != "fulfilled" or g.get("depends_on")
                     for g in review.get("guarantees", {}).values())):
            row.update(final_status="conditional", final_reason=review.get("reason", "仍有必要保障待证。"))
        elif status == "conditional" or review.get("status") == "conditional":
            row.update(final_status="conditional", final_reason=review.get("reason", "仍有必要保障待证。"))


def lower_only_condition(row):
    """Trust explicit attribution, never guess scope from arbitrary prose."""
    review = current_review(row) or {}
    if review.get("feedback") or review.get("assumptions") or review.get("issues"):
        return False
    return (review.get("reason", "").startswith("仅待下层兑现：")
            or bool(review.get("dependencies")))


def _check_spec(spec, version):
    if (not isinstance(spec, dict) or spec.keys() != SPEC_FIELDS
            or any(not isinstance(item, str) or not item.strip() for item in spec.values())
            or version != digest(spec)):
        raise ValueError("stage-two spec does not match its version")


def _check_record(row, format_version):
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
    if format_version == 4:
        history = row.get("reviews", {})
        if history and row.get("current_review_id") not in history:
            raise ValueError("current review reference is missing")
        for item in history.values():
            if item["spec_version"] not in versions:
                raise ValueError("review references an unknown spec")
        return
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


def read_checkpoint(path):
    """Return the saved result and the digest of the original file bytes."""
    data = Path(path).read_bytes()
    state = json.loads(data)
    if isinstance(state, dict) and state.get("implementation") == "stage2_component":
        from stage2_component.result import project_functions, validate_checkpoint
        validate_checkpoint(state)
        project_functions(state)
        return state, sha256(data).hexdigest()
    version = state.get("schema_version") if isinstance(state, dict) else None
    if type(version) is not int or version not in (1, 2, 3, RESULT_VERSION):
        raise ValueError("expected a stage-two result with schema_version 1, 2, 3 or 4")
    if version >= 2:
        records, functions = state.get("records"), state.get("functions")
        if (not isinstance(records, dict) or not isinstance(functions, dict)
                or functions.keys() - records.keys()
                or state.get("checkpoint_version") != version):
            raise ValueError("invalid stage-two result storage")
        for row in functions.values():
            if not isinstance(row, dict) or {"draft", "spec", "supplies"} & row.keys():
                raise ValueError("stage-two function summary repeats canonical contract data")
        for row in records.values():
            if version == 4 and "supplies" in row:
                table = row.get("supply_versions", {})
                if any(digest(terms) != version_id for version_id, terms in table.items()):
                    raise ValueError("supply text differs from its version")
                try:
                    row["supplies"] = [{"call_ids": item["call_ids"], **table[item["version"]]}
                                       for item in row["supplies"]]
                except KeyError as exc:
                    raise ValueError("unknown supply version") from exc
            _check_record(row, version)
    return state, sha256(data).hexdigest()


def load_bound_graph(state, checkpoint_path, stage1_result=None):
    """Load the bound baseline once and make the logical graph available to consumers."""
    if state.get("implementation") == "stage2_component":
        from stage2_component.result import load_bound_graph as load_component_graph
        return load_component_graph(state, checkpoint_path, stage1_result)
    path = (Path(stage1_result) if stage1_result is not None
            else Path(checkpoint_path).resolve().parent / state["stage1_result"]).resolve(strict=True)
    baseline, fingerprint = read_stage1(path, expected_sha256=state["identity"]["stage1_sha256"])
    if state["schema_version"] >= 3:
        graph = WorkGraph.from_records(baseline, SnapshotPaths(baseline), state["records"])
        graph.check_frozen(state["run"])
        state.update(graph.fields())
    restore_function_views(state)
    return path, baseline, fingerprint


def read_stage2(path, *, stage1_result=None):
    """Return the full logical result and the digest of the physical checkpoint."""
    state, fingerprint = read_checkpoint(path)
    if state["schema_version"] >= 3 or state.get("implementation") == "stage2_component":
        load_bound_graph(state, path, stage1_result)
    return state, fingerprint


def function_draft(state, function_id):
    """Return the stage-three draft view of a function's current contract."""
    if state.get("implementation") == "stage2_component":
        from stage2_component.result import function_draft as component_draft
        return component_draft(state, function_id)
    if state.get("schema_version", 1) == 1:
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
        "assumptions": (current_review(record) or {}).get("assumptions", []) or (
            [{"clause": record.get("final_reason") or (current_review(record) or {}).get("reason", "必要保障仍待证。"),
              "source": "stage2_review"}]
            if record.get("final_status", record.get("status")) == "conditional" else []),
        "uncovered": [],
        "evidence": record["evidence"],
        "common_needs": record["common_needs"],
        "call_requirements": [
            {"call_id": call_id, **{field: supply[field] for field in ("condition", "available", "needed")}}
            for supply in record["supplies"] for call_id in supply["call_ids"]
        ],
    }
