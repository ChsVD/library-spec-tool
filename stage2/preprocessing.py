"""Prove an isolated source macro statement disappears in a recorded C unit."""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

from stage1.backend import resolve_clang
from .inputs import digest


MACRO_OPTION = re.compile(r"[A-Za-z_]\w*(?:=[^\r\n]*)?")
DRIVER_FLAG = re.compile(r"-(?:std=[A-Za-z0-9+]+|m32|m64|pthread|fPIC|fpic|O[0123sgz]|g|Wall|Wextra)")
LINE_MARKER = re.compile(r'#\s+(\d+)\s+"([^"]+)"(?: [1-4])*')
DEFINE = re.compile(r"#define\s+([A-Za-z_]\w*)(\([^)]*\))?(?:[ \t]+(.*))?")
UNDEF = re.compile(r"#undef\s+([A-Za-z_]\w*)")
LINE_DIRECTIVE = re.compile(rb"(?:#|%:|\?\?=)(?:\s|/\*[\s\S]*?\*/)*(?:line\b|\d)")
SPLICE = re.compile(rb"(?:\\|\?\?/)\r?\n")


def replay_arguments(project, source, command):
    """Relocate verified snapshot paths and retain only supported driver flags."""
    recorded_source = Path(command["file"])
    recorded_cwd = Path(command.get("directory", ""))
    relative = source.relative_to(project)
    if not recorded_source.is_absolute() or not recorded_cwd.is_absolute():
        raise ValueError("compile command must describe an absolute source and directory")
    recorded_root = recorded_source.parents[len(relative.parts) - 1]
    if recorded_root / relative != recorded_source:
        raise ValueError("compile command source does not match the snapshot")
    cwd = (project / recorded_cwd.relative_to(recorded_root)).resolve(strict=True)
    if not cwd.is_relative_to(project):
        raise ValueError("compile directory escapes the snapshot")
    executable, *args = command["arguments"]
    if not re.fullmatch(r"clang(?:-\d+)?", Path(executable).name):
        raise ValueError("compile command was not recorded for Clang")

    flags, input_seen = [], False
    args = iter(args)
    for arg in args:
        if arg in ("-o", "-MF", "-MT", "-MQ"):
            next(args)
        elif arg in ("-c", "-MMD", "-MD", "-MP"):
            continue
        elif Path(os.path.normpath(recorded_cwd / arg)) == recorded_source:
            input_seen = True
        elif arg.startswith(("-D", "-U")):
            macro = arg[2:] or next(args)
            if not MACRO_OPTION.fullmatch(macro):
                raise ValueError("unsupported macro argument")
            flags.append(arg[:2] + macro)
        elif arg.startswith("-I") or arg in ("-isystem", "-iquote", "-idirafter"):
            name = "-I" if arg.startswith("-I") else arg
            include = Path(arg[len(name):] or next(args))
            mapped = project / include.relative_to(recorded_root) if include.is_absolute() else cwd / include
            mapped = mapped.resolve()
            if not mapped.is_relative_to(project):
                raise ValueError("include directory escapes the snapshot")
            flags.extend((name, str(mapped)))
        elif DRIVER_FLAG.fullmatch(arg):
            flags.append(arg)
        else:
            raise ValueError("compile command contains an unsupported option")
    if not input_seen:
        raise ValueError("compile command did not name the recorded source")
    return cwd, flags


def find_empty_expansions(output, source_alias, candidates, materials):
    aliases = {str(path): alias for alias, path in materials.paths.items() if alias.startswith("project/")}
    project = (materials.root / "project").resolve()
    active, proofs, touched = {}, {}, set()
    here, line = None, 0
    for text in output.splitlines():
        if marker := LINE_MARKER.fullmatch(text):
            line, raw_path = int(marker[1]), marker[2]
            here = aliases.get(raw_path)
            if Path(raw_path).is_relative_to(project) and here is None:
                raise ValueError("preprocessing read an unpinned snapshot file")
            if here:
                touched.add(here)
            continue
        if definition := DEFINE.fullmatch(text):
            name = definition[1]
            active.pop(name, None)
            if here and definition[2] is not None and not (definition[3] or "").strip():
                active[name] = {"path": here, "start": line, "end": line}
        elif undefinition := UNDEF.fullmatch(text):
            active.pop(undefinition[1], None)
        elif here == source_alias and line in candidates and text.strip() == ";":
            column, name = candidates[line]
            if origin := active.get(name):
                proofs[line, column] = {"macro": name, "definition": origin, "expansion": ";"}
        line += 1
    for alias in touched:
        data = materials.paths[alias].read_bytes()
        if sha256(data).hexdigest() != materials.digests[alias] or LINE_DIRECTIVE.search(SPLICE.sub(b"", data)):
            raise ValueError("preprocessing line identity cannot be verified")
    return proofs


def empty_statements(materials, node, alias, syntax_calls, eligible_lines):
    """Return proof only for a single configured primary C translation unit."""
    command = materials.compile_records.get(alias)
    if (not command or not alias.endswith(".c") or materials.compilation_units(node) != [alias]):
        return {}
    counts = Counter(row[0] for row in syntax_calls)
    source_lines = materials.lines(alias)
    candidates = {
        line: (column, name) for line, column, name in syntax_calls
        if line in eligible_lines and counts[line] == 1 and re.fullmatch(r"[A-Za-z_]\w*", name)
        and re.fullmatch(r"[ \t]*" + re.escape(name) + r"\s*\([^;]*\)\s*;\s*", source_lines[line - 1])
    }
    if not candidates:
        return {}
    source = materials.paths[alias]
    provenance = materials.stage1["provenance"]
    # Legacy snapshots have no path; only those may search the current PATH.
    # Compiler selection failures are configuration errors, not missing proofs.
    clang = resolve_clang(provenance.get("clang_path"))
    try:
        cwd, flags = replay_arguments((materials.root / "project").resolve(), source, command)
        prefix = [clang, "--no-default-config"]
        version = subprocess.check_output([*prefix, "--version"], text=True, timeout=3).splitlines()[0]
        target = subprocess.check_output([*prefix, "-dumpmachine"], text=True, timeout=3).strip()
        if version != provenance.get("clang_version") or target != provenance.get("clang_default_target"):
            return {}
        output = subprocess.check_output([*prefix, *flags, "-E", "-dD", str(source)], cwd=cwd,
                                         stderr=subprocess.DEVNULL, text=True, timeout=10)
        proofs = find_empty_expansions(output, alias, candidates, materials)
    except (OSError, StopIteration, ValueError, IndexError, subprocess.SubprocessError):
        return {}
    return {key: {**proof, "translation_unit": alias, "compile_command_sha256": digest(command)}
            for key, proof in proofs.items()}
