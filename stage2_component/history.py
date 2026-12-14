"""Candidate snapshots and the component review trail."""
from copy import deepcopy
from itertools import islice

from stage2.inputs import digest


SUPPLY_FIELDS = ("condition", "available", "needed")
WRITER_FIELDS = ("answers", "answer_updates", "answer_sources", "withdrawn_answers", "issue_answers",
                 "change_reason", "no_change_reason", "contract_proposals")


def supplies(row):
    """Expand call-site groups so regrouping alone does not count as a change."""
    return {key: {field: item[field] for field in SUPPLY_FIELDS}
            for item in row.get("supplies", [])
            for key in item.get("call_ids", [item.get("call_id")]) if key is not None}


def draft_version(row):
    """The body hash used by checkpoints predating candidate snapshots."""
    return digest({"specs": row.get("specs", {}), "supplies": row.get("supplies", [])})


def candidate(row):
    return {"specs": row.get("specs", {}), "supplies": row.get("supplies", []),
            "common_needs": row.get("common_needs", []), "evidence": row.get("evidence", [])}


def lower_spec_versions(cid, rows, owners, calls):
    versions = {}
    for key, call in calls.items():
        callee = call.get("callee")
        owner = owners.get(callee)
        if owners.get(call["caller"]) == cid and owner is not None and owner != cid:
            spec = rows[owner].get("specs", {}).get(callee)
            versions[key] = digest(spec) if spec is not None else None
    return versions


def save_snapshot(row, *, task_id, tag, input_versions, writer=None, legacy=False):
    """Record a full candidate before a reviewer can see it."""
    snapshot = {**candidate(row), "parent_snapshot_id": row.get("current_snapshot_id"),
                "task_id": task_id, "tag": tag, "draft_version": draft_version(row),
                "input_versions": input_versions,
                "writer": {key: writer[key] for key in WRITER_FIELDS if writer and key in writer}}
    if legacy:
        snapshot["legacy"] = True
    if not snapshot["writer"].keys() & {"change_reason", "no_change_reason"}:
        snapshot["writer"]["change_reason"] = {
            "legacy": "保存历史检查点中现存的组稿。",
            "initial": "提交首次完整组稿。",
            "own_spec": "回应本组审核反馈。",
            "upstream_change": "重新核对更新后的入口供需。",
            "callee_question": "答复直接下层的反馈。",
        }["legacy" if legacy else tag]
    snapshot_id = digest(snapshot)
    row.setdefault("snapshots", {})[snapshot_id] = deepcopy(snapshot)
    row["current_snapshot_id"] = snapshot_id
    return snapshot_id


def matches_snapshot(row, snapshot_id):
    snapshot = row.get("snapshots", {}).get(snapshot_id)
    return (snapshot is not None and snapshot_id == row.get("current_snapshot_id")
            and candidate(snapshot) == candidate(row))


def answer_snapshot_ids(snapshot, snapshot_id):
    writer = snapshot.get("writer", {})
    amended = writer.get("answer_updates", writer.get("answers", {}))
    return {**writer.get("answer_sources", {}), **dict.fromkeys(amended, snapshot_id)}


def open_issues(row):
    return {key: issue for key, issue in row.get("issues", {}).items() if issue.get("status", "open") == "open"}


def publication_is_refuted(row):
    review = row.get("review") or {}
    return (row.get("status") == "blocked" or review.get("status") == "blocked"
            or any(issue.get("kind") in {"spec_error", "counterexample"} for issue in open_issues(row).values()))


def publication_inputs(row):
    for field in ("published_incoming_versions", "review_incoming_versions"):
        if field in row:
            return row[field] or {}
    for entry in reversed(row.get("reviews", [])):
        if not entry.get("stale") and entry["review"].get("status") in {"approved", "conditional"}:
            return entry.get("incoming_versions") or {}
    return {}


def apply_issues(row, review, *, snapshot_id, review_id, incoming_versions):
    """Apply findings from a current review and resolve its local issue indices."""
    incoming = review.get("issues", [])
    updates = review.get("issue_updates", [])
    if not (incoming or updates):
        return []
    issues = row.setdefault("issues", {})
    attribution = {"snapshot_id": snapshot_id, "review_id": review_id,
                   "incoming_versions": incoming_versions}
    for update in updates:
        key = update["issue_id"]
        issues[key] = deepcopy({**issues[key], **attribution, "status": update["status"],
                                "status_reason": update["reason"]})
    new_ids = []
    for issue in incoming:
        finding = {**issue, "call_ids": sorted(issue["call_ids"])}
        key = digest({field: (" ".join(value.split()) if isinstance(value, str) else value)
                      for field, value in finding.items()})
        prior = issues.get(key, {})
        issues[key] = deepcopy({**finding, **attribution, "status": "open", "status_reason": issue["reason"],
                                "opened_snapshot_id": prior.get("opened_snapshot_id", snapshot_id),
                                "opened_review_id": prior.get("opened_review_id", review_id)})
        new_ids.append(key)
    return new_ids


def snapshot_summary(snapshot_id, snapshot):
    return {"snapshot_id": snapshot_id, "parent_snapshot_id": snapshot["parent_snapshot_id"],
            "tag": snapshot["tag"], "writer": snapshot["writer"], "draft_version": snapshot["draft_version"]}


def changed_keys(before, after):
    missing = object()
    return sorted(key for key in before.keys() | after.keys() if before.get(key, missing) != after.get(key, missing))


def reverse_issue_updates(row):
    review = row.get("reverse_reviews", {}).get(row.get("current_reverse_id"), {}).get("review", {})
    return {update["issue_id"]: update for update in review.get("issue_updates", [])}


def history_context(row):
    snapshots = row.get("snapshots", {})
    current_id = row.get("current_snapshot_id")
    current = snapshots.get(current_id)
    reviews = row.get("reviews", [])
    reverse_updates = reverse_issue_updates(row)
    result = {"open_issues": open_issues(row),
              "reverse_issue_updates": reverse_updates, "recent_reviews": reviews[-2:],
              "snapshot_count": len(snapshots), "review_count": len(reviews),
              "issue_count": len(row.get("issues", {}))}
    if current is not None:
        parent_id = current["parent_snapshot_id"]
        parent = snapshots.get(parent_id, {})
        result.update(current_snapshot=snapshot_summary(current_id, current),
                      previous_snapshot_id=parent_id,
                      latest_diff={"spec_ids": changed_keys(parent.get("specs", {}), current["specs"]),
                                   "supply_call_ids": changed_keys(supplies(parent), supplies(current)),
                                   "common_needs_changed": parent.get("common_needs", []) != current["common_needs"],
                                   "evidence_changed": parent.get("evidence", []) != current["evidence"],
                                   "incoming_call_ids": changed_keys(
                                       parent.get("input_versions", {}).get("incoming_versions") or {},
                                       current["input_versions"].get("incoming_versions") or {})})
    return deepcopy(result)


def read_history(row, action):
    """Read the newest history first or retrieve one full, immutable draft."""
    if action.keys() - {"tool", "section", "snapshot_id", "offset", "limit"}:
        raise ValueError("unknown history argument")
    snapshots = row.get("snapshots", {})
    if "snapshot_id" in action:
        key = action["snapshot_id"]
        if not isinstance(key, str) or key not in snapshots:
            raise ValueError("unknown candidate snapshot_id")
        return deepcopy({"snapshot_id": key, **snapshots[key]})
    section, offset, limit = action.get("section", "snapshots"), action.get("offset", 0), action.get("limit", 5)
    if type(offset) is not int or offset < 0 or type(limit) is not int or not 1 <= limit <= 20:
        raise ValueError("history requires offset >= 0 and a limit from 1 to 20")
    if section == "snapshots":
        total = len(snapshots)
        entries = (snapshot_summary(key, snapshots[key]) for key in reversed(snapshots))
    elif section == "reviews":
        reviews = row.get("reviews", [])
        total, entries = len(reviews), reversed(reviews)
    elif section == "issues":
        issues = row.get("issues", {})
        updates = reverse_issue_updates(row)
        total = len(issues)
        entries = ({"issue_id": key, **issues[key],
                    **({"reverse_update": updates[key]} if key in updates else {})} for key in reversed(issues))
    else:
        raise ValueError("history section must be snapshots, reviews or issues")
    end = min(total, offset + limit)
    items = list(islice(entries, offset, end)) if offset < total else []
    return deepcopy({"section": section, "items": items, "total": total,
                     "next_offset": end if end < total else None})
