"""Read published compiler-builtin rules and bind their versions to call sites."""
from hashlib import sha256
import json
from pathlib import Path
import re

DEFAULT_ROOT = Path(__file__).resolve().parents[1] / "stage2" / "contracts"
CONTRACT_ID = re.compile(r"(?:stdlib/[a-z][a-z0-9_]*|extensions/clang)/[a-z][a-z0-9_]*")
MODE_OPTIONS = ("-std=", "--std=")
TARGET_OPTIONS = ("--target=", "-target=")
PAIRED_OPTIONS = {"-arch", "-march", "-mcpu", "-mtune", "-mabi", "-isysroot", "--sysroot"}


def digest(value):
    # Published profiles and rule versions use this canonical JSON encoding.
    return sha256(json.dumps(value, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def compiler_profile(node, provenance, compile_args, alias, ambiguous=()):
    compiler = provenance.get("clang_version")
    default_mode = provenance.get("clang_default_c_mode")
    default_target = provenance.get("clang_default_target")
    profiles = []
    if not compiler:
        return None
    for unit in node.get("translation_units", ()):
        unit_path = alias(unit["library"], unit["path"])
        args = compile_args.get(unit_path)
        if not args or unit_path in ambiguous:
            return None
        mode, target, explicit_mode = default_mode, default_target, False
        flags = []
        for index, arg in enumerate(args):
            if arg.startswith("@") or arg in ("-Xclang", "-cc1", "-Xarch_host") or arg.endswith("=native"):
                return None
            if arg.startswith(MODE_OPTIONS) or arg == "-ansi":
                mode = "c90" if arg == "-ansi" else arg.split("=", 1)[1]
                explicit_mode = True
            elif arg in ("-target", "--target"):
                if index + 1 >= len(args):
                    return None
                target = args[index + 1]
            elif arg.startswith(TARGET_OPTIONS):
                target = arg.split("=", 1)[1]
            elif arg in PAIRED_OPTIONS:
                if index + 1 >= len(args):
                    return None
                flags.extend([arg, args[index + 1]])
            elif arg.startswith(("--sysroot=", "-m", "-f", "-O", "-pedantic")):
                flags.append(arg)
        if not mode or not target or (not explicit_mode and target != default_target):
            return None
        profiles.append({"compiler": compiler, "language": mode, "target": target, "options": flags})
    return profiles[0] if profiles and all(profile == profiles[0] for profile in profiles) else None


class BuiltinContracts:
    """A batch reads only published rules and pins their actual bodies."""

    def __init__(self, root=DEFAULT_ROOT):
        self.root = Path(root)

    def collect(self, calls, nodes, provenance, compile_args, alias, *, ambiguous=()):
        relevant = {key: call for key, call in calls.items()
                    if call["kind"] == "external" and call.get("detail", {}).get("kind") == "compiler_builtin"}
        result = {"rules": {}, "calls": {}, "gaps": []}
        if not relevant:
            return result
        try:
            index = json.loads((self.root / "index.json").read_text(encoding="utf-8"))
        except FileNotFoundError:
            index = {"bindings": {}, "heads": {}}
        profiles, revisions = {}, {}
        for key, call in relevant.items():
            caller, operation = call["caller"], call["detail"]["name"]
            if caller not in profiles:
                profiles[caller] = compiler_profile(nodes[caller], provenance, compile_args, alias, ambiguous)
            profile = profiles[caller]
            row = {"operation": operation, "location": call["location"], "profile": profile}
            bindings = index["bindings"].get(operation, {})
            profile_key = digest(profile) if profile else None
            if profile_key is None:
                row["status"] = "configuration_unknown"
            elif profile_key not in bindings:
                row["status"] = "configuration_mismatch" if bindings else "missing"
            else:
                ident = bindings[profile_key]
                ref = index["heads"][ident][profile_key]
                version = ref["version"]
                revision = ident, profile_key, version
                if revision not in revisions:
                    revisions[revision] = self._load(ident, profile_key, ref)
                spec = revisions[revision]
                if operation not in spec["operations"]:
                    raise ValueError(f"published builtin rule {ident} does not contain {operation}")
                result["rules"][ref["digest"]] = spec
                row.update(status="matched", id=ident, version=version, digest=ref["digest"])
            result["calls"][key] = row
            if row["status"] != "matched":
                result["gaps"].append({"call_id": key, "operation": operation, "location": row["location"],
                                       "reason": row["status"]})
        return result

    def _load(self, ident, profile_key, ref):
        version = ref["version"]
        if not isinstance(ident, str) or not CONTRACT_ID.fullmatch(ident) or type(version) is not int or version < 1:
            raise ValueError("invalid published builtin rule head")
        path = self.root / ident / profile_key / f"v{version}.json"
        record = json.loads(path.read_text(encoding="utf-8"))
        spec = record["spec"]
        if (record["version"] != version or digest(record["profile"]) != profile_key
                or spec["id"] != ident or digest(spec) != ref["digest"]):
            raise ValueError(f"published builtin rule revision disagrees with its index: {ident}")
        return spec
