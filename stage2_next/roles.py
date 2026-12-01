"""Minimal local spec, immutable call supply, and one function-level review."""
import re

from .exchange import encode, request
from .inputs import digest

CONFIG = ("\ncompile_arguments 按配置去重。需要具体编译单元时调用 get_compilation_context(path 或 cursor)。"
          "macro_source_candidates 是源码线索，需结合条件和编译配置判断是否生效。")

WRITE = """起草当前 C 函数在本轮实际用法所需的中文自然语言规约。顶层条款和已提供的上层供需是范围。
前置条件只列实际用法需提供的条件。保证只列实际依赖或顶层要求的性质。确认当前源码可以兑现。
先写一份统一 spec。只有影响前提、结果、所有权或使用时才在同一正文内保留条件区别。
所有直接调用位置按实际条件共享或拆分供需。供写到达时能提供的条件和资源；需写随后实际依赖的结果。
允许处理失败时应明确允许失败；尝试操作只需作出尝试及约定后的继续行为。简洁交稿。
使用包中的已发布内建条款并保留缺口。内建位置由工具绑定，不需要为它们单独列供需。
返回 {"spec":{"signature":"...","pre_condition":"...","post_condition":"..."},
"supplies":[{"call_ids":["..."],"condition":"...","available":"...","needed":"..."}]}。
每个 required_call_id 正好出现一次。相同的 condition、available、needed 可按多个位置共用一条。
可选 common_needs:[{kind:"definition|lemma|strategy",use:"...",need:"...",evidence:[{path,start,end}]}]。
仅在确实需要阶段三公共内容时填写。"""

REVISE = """按当前函数的审核意见修正自己的中文 spec。所有上层用途、顶层条款和下层供需固定。
能通过删减或限定没有实际用途的额外承诺解决时，用最小修改。保留上层实际依赖的必要保证。
返回 {"spec":{"signature":"...","pre_condition":"...","post_condition":"..."}}，
或确实无法单改正文时返回 {"cannot_revise":"具体原因"}。"""

REVIEW = """同一次任务完成上层够用和本地能兑现两项检查，一次给一个处置结果。
上层够用：逐一看实际用法所提供的资源满足前置条件，必要返回保证足以支持下一步和顶层承诺。
缺失的上层供需按位置识别是否影响判断，已知用法应继续核对。自然术语已表达所需保证时直接采用。
本地能兑现：检查当前源码的合法路径，固定上下层供需及同版内建条款。验证当前实现实际能提供调用资源，
假设各直接 callee 满足草案对它拟定的供需，检查其中允许的成功与失败。尝试操作只需作出尝试并按约定继续。
只有特定源码事实会改变结论时才补查；常规审核止于当前函数。
先判断单改 spec 能否解决，优先删减或限定无实际用途的额外承诺。有实质问题时一次指出已发现的全部问题。
approved 两项均成立；revise 单改正文可解决；conditional 缺决定性事实；blocked 合法情况下固定供需内存在
无法通过单改 spec 解决的冲突。blocked 要有符合公共前提的具体情况、被违反的条款和供需来源。
返回 {"status":"approved|revise|conditional|blocked","reason":"...",
"issues":[{"clause":"...","detail":"...","call_ids":["..."]}]}。
通过时可省略 issues。其余状态给出至少一个实质问题。call_ids 可选，只有与问题相关时列出。"""


def text(row, field):
    value = row.get(field)
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"expected nonempty {field}")
    return value.strip()


def spec(value):
    if not isinstance(value, dict) or value.keys() != {"signature", "pre_condition", "post_condition"}:
        raise ValueError("spec requires signature, pre_condition and post_condition")
    return {key: text(value, key) for key in ("signature", "pre_condition", "post_condition")}


def covers_interval(path, start, end, delivered):
    high = start - 1
    for row in sorted(delivered, key=lambda item: item["start"]):
        if row["path"] == path and row["start"] <= high + 1:
            high = max(high, row["end"])
    return high >= end


def require_evidence(value, delivered):
    if not isinstance(value, list) or not value:
        raise ValueError("cite delivered source for every common need")
    for ref in value:
        if not isinstance(ref, dict) or ref.keys() != {"path", "start", "end"}:
            raise ValueError("evidence requires path, start and end")
        if (type(ref["start"]) is not int or type(ref["end"]) is not int
                or not 1 <= ref["start"] <= ref["end"]
                or not covers_interval(ref["path"], ref["start"], ref["end"], delivered)):
            raise ValueError("evidence must cite complete delivered lines")
    return value


def write_report(report, delivered, ids):
    if not isinstance(report, dict) or set(report) - {"spec", "supplies", "common_needs"}:
        raise ValueError("write only the spec, supplies and optional common_needs")
    result = {"spec": spec(report.get("spec")), "supplies": [], "common_needs": []}
    supplies = report.get("supplies")
    if not isinstance(supplies, list):
        raise ValueError("supplies must be a list")
    seen = set()
    for row in supplies:
        if not isinstance(row, dict) or row.keys() != {"call_ids", "condition", "available", "needed"}:
            raise ValueError("invalid supply")
        keys = row["call_ids"]
        if (not isinstance(keys, list) or not keys or any(not isinstance(key, str) or key not in ids for key in keys)
                or len(keys) != len(set(keys)) or seen.intersection(keys)):
            raise ValueError("supplies must identify distinct direct call sites")
        seen.update(keys)
        result["supplies"].append({"call_ids": sorted(keys), **{key: text(row, key)
                                  for key in ("condition", "available", "needed")}})
    if seen != set(ids):
        raise ValueError("supplies must cover every required_call_id")
    needs = report.get("common_needs", [])
    if not isinstance(needs, list):
        raise ValueError("common_needs must be a list")
    for row in needs:
        if (not isinstance(row, dict) or row.keys() != {"kind", "use", "need", "evidence"}
                or row["kind"] not in ("definition", "lemma", "strategy")):
            raise ValueError("invalid common need")
        result["common_needs"].append({"kind": row["kind"], "use": text(row, "use"), "need": text(row, "need"),
                                       "evidence": require_evidence(row["evidence"], delivered)})
    result["evidence"] = [{k: delivered[0][k] for k in ("path", "start", "end")}]
    return result


def revise_report(report, _):
    if isinstance(report, dict) and report.keys() == {"spec"}:
        return {"spec": spec(report["spec"])}
    if isinstance(report, dict) and report.keys() == {"cannot_revise"}:
        return {"cannot_revise": text(report, "cannot_revise")}
    raise ValueError("revise own spec only or explain why it is impossible")


def review_report(report, _, call_ids):
    if (not isinstance(report, dict) or set(report) - {"status", "reason", "issues"}
            or report.get("status") not in ("approved", "revise", "conditional", "blocked")):
        raise ValueError("review requires a local disposition and reason")
    status = report["status"]
    issues = report.get("issues", [])
    if not isinstance(issues, list) or bool(issues) == (status == "approved"):
        raise ValueError("provide issues only for a substantive finding")
    result = []
    for row in issues:
        if not isinstance(row, dict) or set(row) - {"clause", "detail", "call_ids"}:
            raise ValueError("issue requires a clause and its reason")
        keys = row.get("call_ids", [])
        if not isinstance(keys, list) or any(not isinstance(key, str) or key not in call_ids for key in keys):
            raise ValueError("issue names unknown call site")
        result.append({"clause": text(row, "clause"), "detail": text(row, "detail"), "call_ids": keys})
    return {"status": status, "reason": text(report, "reason"), "issues": result}


def upstream(incoming, records):
    rows = {}
    for key, site in incoming.items():
        caller = records.get(site["caller"])
        if caller is None:
            continue
        draft = caller.get("draft")
        supply = next((item for item in draft["supplies"] if key in item["call_ids"]), None) if draft else None
        rows[key] = {"caller": site["caller"], "location": site["location"], "supply": None,
                     "caller_review": caller.get("review", {}).get("status")}
        if supply:
            rows[key]["supply"] = {k: supply[k] for k in ("condition", "available", "needed")}
        else:
            rows[key]["missing"] = "上层尚未提供续用供需。"
    return rows


def make_packet(task, graph, records, materials, builtin, max_chars):
    ident = task["function_id"]
    node = graph.nodes[ident]
    loc = node["source"]
    path = materials.alias(node["library"], loc["path"])
    body = materials.read(path, loc["line"], loc["end_line"], exact=True)
    if len(body["text"]) > max_chars // 2:
        end = body["start"]
        size = 0
        for line in body["text"].splitlines():
            size += len(line) + 1
            if size >= max_chars // 2:
                break
            end += 1
        if end == body["start"]:
            raise ValueError("source line exceeds task context")
        body = materials.read(path, body["start"], end - 1)
    reads = [body]
    top = []
    for alias in materials.top_level:
        lines = materials.lines(alias)
        if lines:
            excerpt = materials.read(alias, 1, len(lines))
            reads.append(excerpt)
            top.append(excerpt)
    outgoing, incoming = graph.outgoing[ident], graph.incoming[ident]
    sites = {key: {**row, "callee_name": graph.nodes.get(row["callee"], {}).get("name")
                   or row["detail"].get("name")} for key, row in outgoing.items()}
    interfaces = {}
    for key, row in outgoing.items():
        callee = row["callee"]
        if row["kind"] != "reuse":
            continue
        has_contract = callee in materials.contracts
        sites[key]["interface_status"] = "available" if has_contract else "missing"
        if has_contract and callee not in interfaces:
            interfaces[callee] = materials.read(**materials.contracts[callee])
            reads.append(interfaces[callee])
    declarations = {}
    for target in sorted({site["callee"] for site in outgoing.values() if site["callee"]}):
        callee = graph.nodes[target]
        declaration = callee["source"]
        alias = materials.alias(callee["library"], declaration["path"])
        declarations[target] = {"name": callee["name"], "type": callee["type"],
                                "path": alias, "line": declaration["line"]}
    names = set(re.findall(r"\b[A-Za-z_]\w*\b", body["text"]))
    macros = []
    for number, line in enumerate(materials.lines(path)[:loc["line"] - 1], 1):
        match = re.match(r"\s*#\s*define\s+([A-Za-z_]\w*)", line)
        if match and match.group(1) in names and len(macros) < 30:
            end = number
            all_lines = materials.lines(path)
            while all_lines[end - 1].endswith("\\") and end < len(all_lines):
                end += 1
            macros.append(materials.read(path, number, end))
    reads.extend(macros)
    packet = {
        "task": task, "function": materials.function(node), "source": body, "source_end": loc["end_line"],
        "top_level": top, "incoming": upstream(incoming, records), "outgoing": sites,
        "required_call_ids": sorted(outgoing.keys() - builtin["calls"].keys()),
        "configuration": materials.stage1["configuration"], "compile_arguments": materials.compilation(node),
        "macro_source_candidates": macros, "declarations": declarations, "reuse_contracts": interfaces,
        "builtins": builtin, "discovery_gaps": records[ident]["discovery"].get("gaps", []),
    }
    allowed = set(materials.paths) if task["kind"] in ("write", "revise") else {
        path, *materials.top_level, *(row["path"] for row in interfaces.values()),
        *(alias for alias in materials.paths if alias.startswith(("background/", f"reference/{node['library']}/"))),
    }
    if len(encode(packet)) >= max_chars - 6000:
        raise ValueError("required task materials exceed the context budget")
    return packet, reads, allowed


def execute(task, graph, records, materials, builtin, factory, *, timeout, max_chars, on_action=None):
    ident, kind = task["function_id"], task["kind"]
    packet, reads, allowed = make_packet(task, graph, records, materials, builtin, max_chars)
    record = records[ident]
    if kind == "write":
        prompt, role = WRITE, "write"
        validator = lambda report, delivered: write_report(report, delivered, packet["required_call_ids"])
    elif kind == "revise":
        prompt, role, validator = REVISE, "write", revise_report
        packet.update(spec=record["candidate"], fixed_supplies=record["draft"]["supplies"], finding=record["review"])
    else:
        prompt, role = REVIEW, "review"
        packet.update(spec=record["candidate"], fixed_supplies=record["draft"]["supplies"])
        validator = lambda report, delivered: review_report(report, delivered, packet["incoming"].keys() |
                                                             packet["outgoing"].keys())
    def read_config(action):
        return materials.compilation_detail(graph.nodes[ident], action)

    source = packet["source"]
    consulted = set()

    def validate(report, delivered):
        value = validator(report, delivered)
        if (kind == "write" or (kind == "review" and value["status"] == "approved")) and not covers_interval(
                source["path"], source["start"], packet["source_end"], delivered):
            raise ValueError("read the remaining function source before submitting")
        if kind == "write":
            value["evidence"][0]["end"] = packet["source_end"]
        consulted.update(row["path"] for row in delivered)
        return value

    value, telemetry = request(factory(role, ident), prompt + CONFIG, packet, materials, validate,
                               timeout=timeout, max_chars=max_chars, initial_reads=reads,
                               allowed_paths=allowed, on_action=on_action,
                               tools={"get_compilation_context": read_config})
    return {"value": value, "telemetry": telemetry, "inputs_sha256": digest(packet),
            "consulted_materials": sorted(consulted)}
