"""Compact value-flow records extracted from successful Clang translation units."""
from collections import defaultdict
from functools import lru_cache
import hashlib
import json
from pathlib import Path


WRAPPERS = {"ImplicitCastExpr", "CStyleCastExpr", "ParenExpr", "ConstantExpr",
            "ExprWithCleanups", "MaterializeTemporaryExpr"}
NONLINEAR_CONTROL = {"ForStmt", "WhileStmt", "DoStmt", "SwitchStmt", "GotoStmt", "IndirectGotoStmt",
                     "GCCAsmStmt", "MSAsmStmt"}


def unwrap(node):
    while node.get("kind") in WRAPPERS and len(node.get("inner", [])) == 1:
        node = node["inner"][0]
    return node


def function_refs(value):
    if value:
        if "function" in value:
            yield value["function"]
        for option in value.get("choices", []):
            yield from function_refs(option["value"])


def referenced_declarations(declarations, calls, flow, keep):
    keep = set(keep)
    for call in calls:
        if call.get("callee"):
            keep.add(call["callee"])
        keep.update(function_refs(call.get("value")))
        for argument in call.get("arguments", []):
            keep.update(function_refs(argument))
    for row in flow.get("writes", []):
        keep.update(function_refs(row["value"]))
    for ident in list(keep):
        previous = declarations.get(ident, {}).get("previous")
        while previous in declarations and previous not in keep:
            keep.add(previous)
            previous = declarations[previous].get("previous")
    return {ident: decl for ident, decl in declarations.items() if ident in keep}


def function_ref(node):
    node = unwrap(node)
    while node.get("kind") == "UnaryOperator" and node.get("opcode") in ("&", "*"):
        node = unwrap(node["inner"][0])
    ref = node.get("referencedDecl", {})
    return ref.get("id") if node.get("kind") == "DeclRefExpr" and ref.get("kind") == "FunctionDecl" else None


@lru_cache(maxsize=128)
def source_bytes(path):
    try:
        return Path(path).read_bytes()
    except OSError:
        return b""


def source_text(node, file):
    start = node.get("range", {}).get("begin", {})
    end = node.get("range", {}).get("end", {})
    start = start.get("spellingLoc", start)
    end = end.get("spellingLoc", end)
    path = start.get("file", file)
    if path != end.get("file", path) or "offset" not in start or "offset" not in end:
        return None
    lo, hi = start["offset"], end["offset"] + end.get("tokLen", 1)
    if not 0 <= lo < hi <= lo + 512:
        return None
    data = source_bytes(path)
    return " ".join(data[lo:hi].decode("utf-8", errors="replace").split()) or None


def site_id(caller, location, spelling, ordinal, project):
    def stable(loc):
        path = Path(loc["path"])
        if project and path.is_relative_to(project):
            path = path.relative_to(project)
        return [path.as_posix(), loc["line"], loc["column"]]

    value = [stable(caller["location"]), caller["symbol"], caller["type"],
             stable(location), stable(spelling), ordinal]
    return "site-" + hashlib.sha256(json.dumps(value).encode()).hexdigest()[:24]


class Flow:
    def __init__(self, position, project):
        self.position = position
        self.project = project
        self.slots = {}
        self.records = {}
        self.parameters = {}
        self.writes = []
        self.calls = {}
        self.occurrences = defaultdict(int)
        self.unordered = set()

    def expr_location(self, node, file):
        return self.position(node.get("range", {}).get("begin", {}), file)

    def conditions(self, node, file, positive):
        loc = self.expr_location(node, file)
        return {"expression": source_text(node, file) or "condition at this source location",
                "value": positive, "location": loc}

    def expression(self, raw, file):
        node = unwrap(raw)
        kind = node.get("kind")
        children = node.get("inner", [])
        symbol = function_ref(node)
        if symbol:
            return {"function": symbol}
        if kind == "DeclRefExpr" and "referencedDecl" in node:
            return {"slot": node["referencedDecl"]["id"]}
        if kind == "MemberExpr" and children and node.get("referencedMemberDecl"):
            return {"member": node["name"], "base": self.expression(children[0], file)}
        if kind == "UnaryOperator" and node.get("opcode") in ("&", "*") and children:
            details = node.get("type", {})
            if node["opcode"] == "*" and "*" in details.get("desugaredQualType", details.get("qualType", "")):
                return {"gap": "pointer_indirection_unresolved", "expression": source_text(node, file)}
            return self.expression(children[0], file)
        if kind == "ConditionalOperator" and len(children) == 3:
            cond, yes, no = children
            return {"choices": [{"value": self.expression(branch, file),
                                 "condition": self.conditions(cond, file, positive)}
                                for branch, positive in ((yes, True), (no, False))]}
        if kind == "CallExpr":
            return {"gap": "runtime_call_result", "expression": source_text(node, file)}
        if kind in ("CXXNullPtrLiteralExpr", "GNUNullExpr") or (kind == "IntegerLiteral" and node.get("value") == "0"):
            return {"gap": "null_pointer"}
        return {"gap": "unsupported_expression", "expression": source_text(node, file)}

    def useful_type(self, node):
        details = node.get("type", {})
        value = details.get("desugaredQualType", details.get("qualType", ""))
        return "*" in value or value.startswith(("struct ", "union ")) or details.get("typeAliasDeclId") in self.records

    def write(self, slot, value, node, file, caller, conditions, kind, order, definite):
        self.writes.append({"slot": slot, "value": value, "location": self.expr_location(node, file),
                            "caller": caller, "conditions": conditions, "kind": kind,
                            "order": order, "definite": definite})

    def initialize(self, slot, value, file, caller, conditions, order, definite):
        node = unwrap(value)
        inner = node.get("inner", [])
        details = node.get("type", {})
        name = details.get("desugaredQualType", details.get("qualType", ""))
        fields = self.records.get(details.get("typeAliasDeclId"), self.records.get(name))
        if node.get("kind") == "InitListExpr" and fields:
            union_field = node.get("field", {}).get("name")
            for field, entry in zip([union_field] if union_field else fields, inner):
                if field and entry.get("kind") != "ImplicitValueInitExpr":
                    member = {"member": field, "base": slot}
                    self.initialize(member, entry, file, caller, conditions, order, definite)
        else:
            self.write(slot, self.expression(value, file), value, file, caller, conditions, "initializer",
                       order, definite)

    def observe(self, node, file, caller, caller_decl, conditions, order, statement):
        if self.project and not Path(file).is_relative_to(self.project):
            return
        kind = node.get("kind")
        children = node.get("inner", [])
        definite = statement is not None and node.get("id") == statement
        if caller and kind in NONLINEAR_CONTROL:
            self.unordered.add(caller)
        if kind == "RecordDecl" and node.get("completeDefinition"):
            fields = [child.get("name") for child in children if child.get("kind") == "FieldDecl"]
            self.records[node["id"]] = fields
            if node.get("name"):
                self.records[node["tagUsed"] + " " + node["name"]] = fields
        if kind == "TypedefDecl":
            for child in children:
                tag = child.get("ownedTagDecl", child.get("decl", {})).get("id")
                if tag in self.records:
                    self.records[node["id"]] = self.records[tag]
        if kind in ("VarDecl", "ParmVarDecl") and self.useful_type(node):
            location = self.position(node.get("loc", {}), file)
            ident = node["id"]
            self.slots[ident] = {"kind": "parameter" if kind == "ParmVarDecl" else "variable",
                                 "name": node.get("name"), "location": location, "caller": caller,
                                 "external": node.get("storageClass") == "extern" or (
                                     not caller and node.get("storageClass") != "static")}
            if kind == "VarDecl" and node.get("init") and children:
                self.initialize({"slot": ident}, children[-1], file, caller, conditions, order,
                                definite and node.get("storageClass") != "static")
        if caller and kind == "FunctionDecl":
            self.parameters[caller] = [c["id"] for c in children if c.get("kind") == "ParmVarDecl"]
        if caller and kind == "BinaryOperator" and node.get("opcode") == "=" and len(children) == 2:
            left, right = children
            if self.useful_type(left):
                self.write(self.expression(left, file), self.expression(right, file), node, file, caller,
                           conditions, "assignment", order, definite)
        if caller and kind == "CallExpr" and children:
            loc = self.expr_location(node, file)
            if not loc:
                return
            begin = node.get("range", {}).get("begin", {})
            spell = self.position(begin.get("spellingLoc", begin), file) or loc
            key = (caller, loc["path"], loc["line"], loc["column"], spell["path"], spell["line"], spell["column"])
            ordinal = self.occurrences[key]
            self.occurrences[key] += 1
            self.calls[node["id"]] = {
                "site_id": site_id(caller_decl, loc, spell, ordinal, self.project),
                "spelling": spell, "expression": source_text(children[0], file),
                "value": self.expression(children[0], file), "conditions": conditions, "order": order,
                "arguments": [self.expression(child, file) if self.useful_type(child) else None
                              for child in children[1:]],
            }

    def branches(self, node, file, context):
        children = node.get("inner", [])
        if node.get("kind") == "IfStmt":
            tests_position = len(children) - (3 if node.get("hasElse") else 2)
            if tests_position < 0:
                return {}
            cond = children[tests_position]
            return {child["id"]: [*context, self.conditions(cond, file, number == 0)]
                    for number, child in enumerate(children[tests_position + 1:])}
        if node.get("kind") == "ConditionalOperator" and len(children) == 3:
            return {child["id"]: [*context, self.conditions(children[0], file, number == 0)]
                    for number, child in enumerate(children[1:])}
        if node.get("kind") == "BinaryOperator" and node.get("opcode") in ("&&", "||") and len(children) == 2:
            return {children[1]["id"]: [*context, self.conditions(children[0], file, node["opcode"] == "&&")]}
        return {}

    def result(self):
        return {"schema_version": 1, "slots": self.slots, "unordered": sorted(self.unordered),
                "parameters": self.parameters, "writes": self.writes}
