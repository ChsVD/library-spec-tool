"""Pinned stage-one snapshot and explicitly supplied contract materials."""
from collections import defaultdict
import hashlib
import json
from pathlib import Path, PurePosixPath

from stage1.inputs import sha256


def digest(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def relative(path):
    result = PurePosixPath(path)
    if result.is_absolute() or ".." in result.parts or "\\" in path:
        raise ValueError(f"invalid material path: {path}")
    return result


class Materials:
    def __init__(self, stage1_path, stage1, output, background, top_level, reuse):
        self.root = stage1_path.parent
        self.stage1 = stage1
        self.paths, self.digests, self.cache = {}, {}, {}
        self.contracts, self.top_level, self.compile_args = {}, [], {}
        self.ambiguous = set()
        self.compile_files, self.compile_records = {}, {}
        self.sources = {key: relative(row["snapshot_root"]).relative_to("project").as_posix()
                        for key, row in stage1["libraries"].items()}
        for row in stage1["provenance"]["snapshot_files"]:
            alias = "project/" + relative(row["path"]).as_posix()
            path = (self.root / alias).resolve(strict=True)
            if not path.is_relative_to(self.root / "project"):
                raise ValueError(f"snapshot path escapes project: {alias}")
            self.add(alias, path, row["sha256"])

        def include(prefix, supplied):
            path = Path(supplied).resolve(strict=True)
            if path.is_file():
                return self.add(f"{prefix}/{path.name}", path)
            if output.is_relative_to(path):
                raise ValueError("output must be outside material directories")
            for file in sorted(path.rglob("*")):
                if file.is_file() and not file.is_symlink() and ".git" not in file.relative_to(path).parts:
                    self.add(f"{prefix}/{file.relative_to(path).as_posix()}", file.resolve())
            return prefix

        for library, row in stage1["libraries"].items():
            for index, path in enumerate(row.get("materials", [])):
                include(f"reference/{library}/{index}", path)
        for index, path in enumerate(background):
            include(f"background/{index}", path)
        if isinstance(top_level, (str, Path)):
            top_level = [top_level]
        for index, path in enumerate(top_level):
            path = Path(path).resolve(strict=True)
            if not path.is_file():
                raise ValueError("top-level requirements must be files")
            self.top_level.append(include(f"requirements/{index}", path))
        if reuse is not None:
            mapping = Path(reuse).resolve(strict=True)
            for ident, row in json.loads(mapping.read_text(encoding="utf-8")).items():
                node = stage1["graph"]["nodes"].get(ident)
                if not node or node["library"] == "target":
                    raise ValueError(f"reuse mapping must identify a reuse function: {ident}")
                alias = include(f"contracts/{ident}", mapping.parent / row["path"])
                self.read(alias, row["start"], row["end"], exact=True)
                self.contracts[ident] = {"path": alias, "start": row["start"], "end": row["end"]}
        self.load_compilation()

    def add(self, alias, path, expected=None):
        if alias in self.paths:
            raise ValueError(f"duplicate material alias: {alias}")
        self.paths[alias] = path
        self.digests[alias] = expected or sha256(path)
        return alias

    def alias(self, library, path):
        if path.startswith("project/"):
            return relative(path).as_posix()
        return f"project/{self.sources[library]}/{relative(path).as_posix()}" if path else f"project/{self.sources[library]}/"

    def lines(self, path):
        if path not in self.paths:
            raise ValueError(f"unknown material alias: {path}")
        if path not in self.cache:
            data = self.paths[path].read_bytes()
            if hashlib.sha256(data).hexdigest() != self.digests[path]:
                raise ValueError(f"pinned material changed: {path}")
            self.cache[path] = data.decode("utf-8", errors="replace").splitlines()
        return self.cache[path]

    def read(self, path, start, end, *, exact=False):
        if type(start) is not int or type(end) is not int or not 1 <= start <= end:
            raise ValueError("expected a positive inclusive source interval")
        lines = self.lines(path)
        if start > len(lines) or (exact and end > len(lines)):
            raise ValueError(f"material interval is outside {path}")
        end = min(end, len(lines))
        return {"path": path, "start": start, "end": end, "text": "\n".join(lines[start - 1:end])}

    def load_compilation(self):
        alias = "project/compile_commands.json"
        if alias not in self.paths:
            return
        grouped = defaultdict(list)
        for item in json.loads("\n".join(self.lines(alias))):
            parts = item["file"].split("/project/")
            for index in range(1, len(parts)):
                candidate = "project/" + "/project/".join(parts[index:])
                if candidate in self.paths:
                    grouped[candidate].append(item)
                    break
        for path, values in grouped.items():
            if any(value != values[0] for value in values):
                self.ambiguous.add(path)
            else:
                record = self.compile_records[path] = values[0]
                self.compile_args[path] = record["arguments"]
                self.compile_files[path] = record["file"]

    @staticmethod
    def function(node):
        return {name: value for name, value in node.items() if name in (
            "id", "name", "symbol", "type", "library", "source", "status", "linkage")}

    def compilation_units(self, node):
        return sorted({self.alias(unit["library"], unit["path"])
                       for unit in node.get("translation_units", [])})

    def compilation(self, node):
        groups, unknown = {}, 0
        for unit in self.compilation_units(node):
            args = self.compile_args.get(unit)
            if args is None:
                unknown += 1
                continue
            semantic = []
            skip = False
            for arg in args:
                if skip:
                    skip = False
                    continue
                if arg in ("-o", "-MF", "-MT", "-MQ"):
                    skip = True
                elif arg not in ("-c", "-MMD", "-MD", self.compile_files.get(unit)):
                    semantic.append(arg)
            key = digest(semantic)
            if key not in groups:
                groups[key] = {"profile_id": key, "example": unit, "count": 0,
                               "arguments": [arg[:300] for arg in semantic[:50]],
                               "arguments_truncated": len(semantic) > 50 or any(len(arg) > 300 for arg in semantic)}
            groups[key]["count"] += 1
        variants = list(groups.values())
        return {"profiles": variants[:4], "profile_count": len(variants), "unavailable_units": unknown,
                "translation_unit_count": unknown + sum(row["count"] for row in variants)}

    def compilation_detail(self, node, action):
        units = self.compilation_units(node)
        path = action.get("path")
        if path is not None:
            if path not in units:
                raise ValueError("compile arguments must refer to a translation unit of this function")
            return {"path": path, "arguments": self.compile_args.get(path)}
        cursor = action.get("cursor", 0)
        if type(cursor) is not int or cursor < 0 or cursor > len(units):
            raise ValueError("invalid translation unit cursor")
        return {"paths": units[cursor:cursor + 50], "next": cursor + 50 if len(units) > cursor + 50 else None}

    def external(self):
        return {key: {"path": str(path), "sha256": self.digests[key]} for key, path in self.paths.items()
                if not key.startswith("project/")}
