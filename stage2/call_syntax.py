"""C syntax hints for edge discovery; no target is established by this scan."""
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import zlib


def binding_ranges(node):
    """Original line intervals that explain a write; these are syntax hints only."""
    def span(item):
        return (item.start_point.row + 1, item.end_point.row + 1)

    statement = node.parent if node.parent.type in ("declaration", "expression_statement") else node
    ranges = [span(statement)]
    ancestor = node.parent
    while ancestor is not None:
        if ancestor.type == "function_definition":
            first, last = span(ancestor)
            if last - first < 20 and ancestor.end_byte - ancestor.start_byte <= 1600:
                return [(first, last)]
            declarator = ancestor.child_by_field_name("declarator")
            if declarator:
                ranges.append((first, span(declarator)[1]))
            break
        condition = ancestor.child_by_field_name("condition")
        if condition:
            ranges.append((span(ancestor)[0], span(condition)[1]))
        if ancestor.type == "else_clause":
            ranges.append((span(ancestor)[0], span(ancestor)[0]))
        ancestor = ancestor.parent
    return sorted(set(ranges))


def scan(data):
    from tree_sitter import Language, Parser
    import tree_sitter_c

    tree = Parser(Language(tree_sitter_c.language())).parse(data)
    calls, hints, errors, owners = [], {}, [], {}
    bindings = {}
    stack = [tree.root_node]
    while stack:
        node = stack.pop()
        line = node.start_point.row + 1
        if node.is_error or node.is_missing:
            errors.append([line, node.end_point.row + 1])
        if node.type == "call_expression":
            name = node.child_by_field_name("function")
            if name is not None:
                col = len(data[node.start_byte - node.start_point.column:node.start_byte].decode("utf8")) + 1
                calls.append([line, col, name.text.decode("utf8"), name.type])
                parent = node.parent
                while parent and parent.type != "function_definition":
                    parent = parent.parent
                if parent:
                    decl = parent.child_by_field_name("declarator")
                    while decl and decl.type != "identifier":
                        decl = decl.child_by_field_name("declarator")
                    if decl:
                        owners[f"{line}:{col}"] = decl.text.decode("utf8")
        if node.type in ("init_declarator", "assignment_expression", "preproc_function_def", "preproc_def",
                         "parameter_declaration", "argument_list"):
            field = {"init_declarator": "declarator", "assignment_expression": "left",
                     "preproc_function_def": "name", "preproc_def": "name",
                     "parameter_declaration": "declarator"}.get(node.type)
            part = node.child_by_field_name(field) if field else node
            todo = [part] if part else []
            while todo:
                item = todo.pop()
                if item.type in ("identifier", "field_identifier"):
                    symbol = item.text.decode("utf8")
                    hints.setdefault(symbol, []).append([line, node.type])
                    if node.type in ("init_declarator", "assignment_expression"):
                        entries = bindings.setdefault(symbol, {}).setdefault(str(line), [])
                        for interval in binding_ranges(node):
                            if interval not in entries:
                                entries.append(interval)
                else:
                    todo.extend(item.named_children)
        stack.extend(reversed(node.named_children))
    return {"calls": calls, "hints": hints, "bindings": bindings, "errors": errors, "owners": owners}


def file_syntax(materials, alias):
    path = materials.paths[alias]
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != materials.digests[alias]:
        raise ValueError("source changed during call enumeration")
    if not hasattr(materials, "_call_syntax"):
        materials._call_syntax = {}
    cache = materials._call_syntax
    if digest not in cache:
        try:
            result = scan(data)
        except ImportError:
            root = Path(os.environ.get("LST_DEPS_ROOT", Path(__file__).resolve().parents[1]))
            python = root / ".venv-graph/bin/python"
            if not python.is_file():
                return {"unavailable": "C parser unavailable; use source or index"}
            try:
                result = json.loads(subprocess.run([str(python), __file__], input=data, capture_output=True,
                                                   check=True, timeout=30).stdout)
            except (subprocess.SubprocessError, OSError, ValueError):
                return {"unavailable": "C parser could not parse this file"}
        cache[digest] = result
    return cache[digest]


def configured_expansions(materials, alias, calls):
    """Use only recorded primary C units and replayable options. A failure supplies no proof."""
    unit = materials.compile_units.get(alias)
    if not calls or not unit:
        return {}, "no recorded primary compilation unit" if calls else "no calls"
    if not hasattr(materials, "_configured_calls"):
        materials._configured_calls = {}
    if alias in materials._configured_calls:
        return materials._configured_calls[alias]
    try:
        result = preprocess_unit(materials, alias, calls, unit), "available"
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        result = {}, str(exc)[:180]
    materials._configured_calls[alias] = result
    return result


def configured_output(materials, alias, unit):
    key = (alias, unit["directory"], tuple(unit["arguments"]))
    if not hasattr(materials, "_preprocessed_units"):
        materials._preprocessed_units = {}
    cache = materials._preprocessed_units
    if alias in getattr(materials, "ambiguous_compile_units", ()):
        raise ValueError("multiple recorded commands for the same unit; configuration is ambiguous")
    if key in cache:
        output, reason = cache[key]
        if reason:
            raise ValueError(reason)
        return zlib.decompress(output).decode("utf8")
    try:
        output = run_preprocessor(materials, alias, unit)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        cache[key] = None, str(exc)[:240]
        raise
    cache[key] = zlib.compress(output, 1), None
    return output.decode("utf8")


def run_preprocessor(materials, alias, unit):
    project = (materials.root / "project").resolve()
    source = materials.paths[alias].resolve()
    old_file = Path(unit["file"])
    relative = source.relative_to(project)
    if not old_file.is_absolute() or len(old_file.parents) < len(relative.parts):
        raise ValueError("source path cannot be relocated")
    old_project = old_file.parents[len(relative.parts) - 1]
    if old_file != old_project / relative:
        raise ValueError("cannot relocate recorded source")
    cwd = (project / Path(unit["directory"]).relative_to(old_project)).resolve(strict=True)
    if not cwd.is_relative_to(project):
        raise ValueError("working directory outside snapshot")
    compiler = "/usr/bin/clang"
    if not re.fullmatch(r"clang(?:-[0-9]+)?", Path(unit["arguments"][0]).name):
        raise ValueError("recorded compiler is not clang")
    env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    version = subprocess.check_output([compiler, "--version"], env=env, text=True, timeout=5).splitlines()[0]
    if version != materials.compiler_info.get("clang_version"):
        raise ValueError("recorded Clang version differs")
    flags = []
    args = iter(unit["arguments"][1:])
    for arg in args:
        if arg in ("-MF", "-MT", "-MQ", "-o"):
            if next(args, None) is None:
                raise ValueError("missing output argument")
        elif arg in ("-MMD", "-MD", "-MP", "-c") or (Path(unit["directory"]) / arg) == old_file:
            continue
        elif arg in ("-D", "-U"):
            macro = next(args, "")
            if not re.fullmatch(r"[A-Za-z_]\w*(?:=.*)?", macro):
                raise ValueError("invalid macro option")
            flags.append(arg + macro)
        elif arg.startswith("-I") or arg in ("-isystem", "-iquote", "-include", "-imacros", "-idirafter"):
            option = "-I" if arg.startswith("-I") else arg
            inc = arg[len(option):] or next(args, "")
            if not inc:
                raise ValueError("missing include directory")
            inc = Path(inc)
            if option in ("-include", "-imacros") and not inc.is_absolute() and ".." not in inc.parts:
                flags.extend([option, str(inc)])
                continue
            location = (project / inc.relative_to(old_project) if inc.is_absolute() else cwd / inc).resolve()
            if not location.is_relative_to(project):
                raise ValueError("include path outside snapshot")
            flags.extend([option, str(location)])
        elif re.fullmatch(r"-(?:[DU][A-Za-z_]\w*(?:=.*)?|std=[a-zA-Z0-9+]+|m32|m64|pthread|fPIC|fpic|O[0123sgz]|Wall|Wextra)", arg):
            flags.append(arg)
        else:
            raise ValueError("unsupported preprocessing option: " + arg)
    proc = subprocess.run([compiler, *flags, "-E", "-dD", str(source)], env=env, cwd=cwd,
                         capture_output=True, timeout=30)
    if proc.returncode:
        raise ValueError(proc.stderr.decode("utf8", "replace").strip()[:240] or "preprocessing failed")
    return proc.stdout


def preprocess_unit(materials, alias, calls, unit):
    raw = configured_output(materials, alias, unit)
    source = materials.paths[alias]
    project = materials.root / "project"
    relative = source.relative_to(project)
    lines = source.read_text().splitlines()
    by_line = {}
    for line, col, expr, _ in calls:
        by_line.setdefault(line, []).append((col, expr))
    macros, result = {}, {}
    here, number = None, 0
    for text in raw.splitlines():
        marker = re.fullmatch(r'# (\d+) "([^"]+)"(?: [1-4])*', text)
        if marker:
            number = int(marker[1])
            name = Path(marker[2])
            here = name.relative_to(project).as_posix() if name.is_relative_to(project) else None
            continue
        definition = re.fullmatch(r"#define (\w+)(\([^)]*\))?(?: (.*))?", text)
        if definition:
            macros[definition[1]] = (definition[3] or "", here, number, bool(definition[2]))
        elif text.startswith("#undef "):
            macros.pop(text.split()[1], None)
        elif here == relative.as_posix() and number in by_line and text.strip():
            for col, expr in by_line[number]:
                if expr not in macros:
                    continue
                body, origin, at, function_like = macros[expr]
                info = {"unit": alias, "macro": expr, "expanded_line": text.strip()[:400]}
                if origin:
                    info["definition"] = {"path": "project/" + origin, "line": at}
                if (function_like and not body.strip() and text.strip() == ";" and
                        len(by_line[number]) == 1 and
                        re.fullmatch(r"\s*" + re.escape(expr) + r"\s*\([^;]*\)\s*;\s*", lines[number-1])):
                    info["empty_statement"] = True
                result[number, col] = info
        number += 1
    return result


def writing_fragments(materials, node, alias, reader):
    """Yield compact writing evidence. Keep each configuration and physical line distinct."""
    start, end = node["source"]["line"], node["source"]["end_line"]
    lines, _ = reader.lines(alias)
    function_lines = lines[start-1:end]
    conditional = any(re.match(r"\s*#\s*(?:if|ifdef|ifndef)\b", line) for line in function_lines)
    names = set(re.findall(r"\b[A-Za-z_]\w*\b", "\n".join(function_lines)))
    units = [alias] if alias in materials.compile_units else list(dict.fromkeys(
        materials.alias(unit["library"], unit["path"]) for unit in node.get("translation_units", [])))
    if not units:
        yield {"path": alias, "line": start, "unknown": "no recorded compilation unit"}
    paths = {alias}
    for unit in units:
        command = materials.compile_units.get(unit)
        if not command:
            yield {"path": alias, "unit": unit, "line": start, "unknown": "missing compilation command"}
            continue
        try:
            raw = configured_output(materials, unit, command)
        except (ValueError, OSError, subprocess.SubprocessError) as exc:
            yield {"path": alias, "unit": unit, "line": start, "unknown": str(exc)[:240]}
            continue
        cwd = materials.paths[unit].parent
        # Include markers may be relative to the recorded working directory.
        old = Path(command["file"])
        cwd = (cwd / os.path.relpath(command["directory"], old.parent)).resolve()
        here, number, seen = None, 0, False
        for text in raw.splitlines():
            marker = re.fullmatch(r'# (\d+) "([^"]+)"(?: [1-4])*', text)
            if marker:
                number = int(marker[1])
                location = (cwd / marker[2]).resolve()
                here = location.relative_to(materials.root).as_posix() if location.is_relative_to(materials.root) else None
                if here in materials.paths:
                    paths.add(here)
                continue
            if here == alias and start <= number <= end:
                seen = True
                original = lines[number-1].strip()
                if text.strip() and (conditional or text.strip() != original) and not text.startswith("#"):
                    yield {"unit": unit, "path": alias, "line": number, "original": original,
                           "expanded_line": text.strip()}
            number += 1
        if not seen:
            yield {"unit": unit, "path": alias, "line": start,
                   "unknown": "function range absent from preprocessor output"}

    # Definitions are source candidates; only the configured output establishes
    # which behavior is active. Include nearby directives even for an inactive alternative.
    for path in sorted(paths, key=lambda path: (path != alias, path)):
        try:
            content, _ = reader.lines(path)
        except (ValueError, OSError) as exc:
            yield {"path": path, "unknown": str(exc)[:240]}
            continue
        # Match multiline typedefs (including function pointers) and tagged
        # aggregates. These are navigational candidates, never config evidence.
        declarations = {}
        typedef_start = None
        braces = 0
        for index, line in enumerate(content):
            if typedef_start is None:
                if not re.match(r"\s*(?:typedef\b|(?:struct|union|enum)\s+\w+\s*\{)", line):
                    continue
                typedef_start = index
                braces = 0
            braces += line.count("{") - line.count("}")
            if braces <= 0 and ";" in line:
                declaration = " ".join(content[typedef_start:index+1]).strip()
                tag = re.search(r"\b(?:struct|enum|union)\s+(\w+)\s*\{", declaration)
                alias_name = re.search(r"\(\s*\*\s*(\w+)\s*\)|\b(\w+)\s*(?:\[[^]]*\])?\s*;\s*$",
                                       declaration.split("}")[-1])
                candidates = [tag[1]] if tag else []
                if declaration.startswith("typedef") and alias_name:
                    candidates.append(alias_name[1] or alias_name[2])
                for name in candidates:
                    if name in names:
                        declarations[typedef_start] = name, index
                        break
                typedef_start = None
        conditions = []
        for index, text in enumerate(content):
            directive = re.match(r"\s*#\s*(if|ifdef|ifndef|elif|else|endif)\b", text)
            if directive:
                kind = directive[1]
                if kind in ("if", "ifdef", "ifndef"):
                    conditions.append([text.strip()])
                elif conditions and kind == "endif":
                    conditions.pop()
                elif conditions:
                    conditions[-1].append(text.strip())
                continue
            macro = re.match(r"\s*#\s*define\s+(\w+)", text)
            name, stop = declarations.get(index, (None, index))
            if macro:
                name = macro[1]
            if name in names:
                while macro and content[stop].rstrip().endswith("\\") and stop+1 < len(content):
                    stop += 1
                yield {"path": path, "start": index+1, "end": stop+1, "candidate": name,
                       "source": "\n".join(content[index:stop+1]),
                       "conditions": [item for group in conditions for item in group]}


if __name__ == "__main__":
    print(json.dumps(scan(sys.stdin.buffer.read())))
