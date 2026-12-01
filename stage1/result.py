"""Encode and read the stage-one result without changing its logical graph."""
from hashlib import sha256
import json
from pathlib import Path


def _read_only(*_args, **_kwargs):
    raise TypeError("stage-one translation unit associations are read-only")


class _SharedList(list):
    __setitem__ = __delitem__ = __iadd__ = __imul__ = _read_only
    append = clear = extend = insert = pop = remove = reverse = sort = _read_only

    def __deepcopy__(self, _memo):
        return self


class _SharedDict(dict):
    __setitem__ = __delitem__ = __ior__ = clear = pop = popitem = setdefault = update = _read_only

    def __deepcopy__(self, _memo):
        return self


def _freeze(value):
    if isinstance(value, dict):
        return _SharedDict((key, _freeze(item)) for key, item in value.items())
    if isinstance(value, list):
        return _SharedList(_freeze(item) for item in value)
    return value


def _unit_key(unit):
    if not isinstance(unit, dict):
        raise ValueError("a stage-one translation unit must be an object")
    if unit.keys() == {"library", "path"}:
        library, path = unit["library"], unit["path"]
        if isinstance(library, (str, type(None))) and isinstance(path, str):
            return library, path
    return json.dumps(unit, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


class _Units:
    def __init__(self):
        self.units, self.groups = [], []
        self.unit_ids, self.group_ids = {}, {}

    def intern(self, units):
        if not isinstance(units, list):
            raise ValueError("stage-one node translation_units must be an array")
        ids = []
        for unit in units:
            key = _unit_key(unit)
            if key not in self.unit_ids:
                self.unit_ids[key] = len(self.units)
                self.units.append(unit)
            ids.append(self.unit_ids[key])
        group = tuple(ids)
        if group not in self.group_ids:
            self.group_ids[group] = len(self.groups)
            self.groups.append(ids)
        return self.group_ids[group]


def pack_stage1(result):
    """Return a storage view, leaving the stage-one API result untouched."""
    graph = result["graph"]
    if result.get("schema_version") != 1 or "translation_units" in graph or "translation_unit_groups" in graph:
        raise ValueError("pack_stage1 expects the logical stage-one graph")
    interned = _Units()
    nodes = {}
    for ident, node in graph["nodes"].items():
        if "translation_unit_group" in node:
            raise ValueError("pack_stage1 expects logical stage-one nodes")
        if "translation_units" not in node:
            nodes[ident] = node
            continue
        compact = dict(node)
        group = interned.intern(compact.pop("translation_units"))
        nodes[ident] = {**compact, "translation_unit_group": group}
    packed_graph = {**graph, "nodes": nodes, "translation_units": interned.units,
                    "translation_unit_groups": interned.groups}
    return {**result, "schema_version": 2, "graph": packed_graph}


def write_stage1(path, result):
    """Write the compact stage-one JSON result."""
    packed = pack_stage1(result)
    Path(path).write_text(json.dumps(packed, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")


def _reference(table, index, name):
    if type(index) is not int or not 0 <= index < len(table):
        raise ValueError(f"invalid stage-one {name} reference: {index!r}")
    return table[index]


def _share_legacy(nodes):
    interned = _Units()
    for node in nodes.values():
        if "translation_unit_group" in node:
            raise ValueError("stage-one translation unit tables are missing")
        if "translation_units" in node:
            node["translation_units"] = interned.intern(node["translation_units"])
    units = [_freeze(unit) for unit in interned.units]
    groups = [_SharedList(units[index] for index in group) for group in interned.groups]
    for node in nodes.values():
        if "translation_units" in node:
            node["translation_units"] = groups[node["translation_units"]]


def _restore_compact(graph):
    nodes = graph["nodes"]
    units = graph.pop("translation_units", None)
    groups = graph.pop("translation_unit_groups", None)
    if not isinstance(units, list) or not all(isinstance(unit, dict) for unit in units) or not isinstance(groups, list):
        raise ValueError("invalid stage-one translation unit tables")
    units = [_freeze(unit) for unit in units]
    restored = []
    for group in groups:
        if not isinstance(group, list):
            raise ValueError("stage-one translation unit group must be an array")
        restored.append(_SharedList(_reference(units, index, "translation unit") for index in group))
    for node in nodes.values():
        if "translation_units" in node:
            raise ValueError("compact stage-one nodes must reference their translation unit group")
        if "translation_unit_group" in node:
            node["translation_units"] = _reference(restored, node.pop("translation_unit_group"),
                                                   "translation unit group")


def read_stage1(path, *, expected_sha256=None):
    """Return the logical result and the digest of the original file bytes."""
    data = Path(path).read_bytes()
    digest = sha256(data).hexdigest()
    if expected_sha256 is not None and digest != expected_sha256:
        raise ValueError("stage-one result does not match the stage-two handoff SHA-256")
    result = json.loads(data)
    version = result.get("schema_version") if isinstance(result, dict) else None
    if (type(version) is not int or version not in (1, 2)
            or result.get("status") not in ("analysis_completed", "partial_analysis")):
        raise ValueError("expected a completed or partial stage-one result with schema_version 1 or 2")
    graph = result["graph"]
    if version == 1:
        if "translation_units" in graph or "translation_unit_groups" in graph:
            raise ValueError("stage-one schema_version 1 cannot contain translation unit tables")
        _share_legacy(graph["nodes"])
    else:
        _restore_compact(graph)
        result["schema_version"] = 1
    return result, digest


def load_stage1(path, *, expected_sha256=None):
    """Load the logical result from either stage-one storage format."""
    result, _ = read_stage1(path, expected_sha256=expected_sha256)
    return result
