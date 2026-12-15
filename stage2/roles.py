"""Batch writing and local review for the frozen stage-two work graph."""
from pathlib import Path
import re

from .exchange import PendingReport, request
from .inputs import digest

CONFIG = ("\ncompile_arguments 按配置去重。批内根据 profile_id 从 compile_profiles 读取对应参数。"
          "需要具体编译单元时调用 get_compilation_context(path 或 cursor)，成批时提供 function_id。"
          "macro_source_candidates 是源码线索，需判断在当前配置下是否生效。")

TAGS = {"initial", "own_spec", "callee_question", "upstream_change"}
GUIDE = Path(__file__).with_name("AGENTS.md").read_text(encoding="utf-8")
BATCH = """top_level 和 builtin_rules 是全批共享材料。单函数包直接给该函数，已发布条款在 builtins.rules。
多函数包逐项列在 tasks；每项 task 以 function_id 标识，
tag 取 initial、own_spec、callee_question 或 upstream_change，反馈保留各自来源。
同一循环组成员在同批时，用这些成员的源码、对外供需和组内调用位置协调结论。
报告格式为 {"results":{"<function_id>":{"tag":"<输入 tag>",...}}}。结果按函数接收，后续仅提交尚未接收的函数。"""

WRITE = """为本轮每个实际使用的 C 函数起草或修订最小中文自然语言规约。
仅依据显式顶层需求与本次任务实际入边推导内部输入域和必要保证；公开 API 身份、旧内部规约和源码其他用途不自动增加验证目标。
把仍待证明的必要保障标成假设或适用限制，说明其来源和影响。由直接下层保障的，写入对应供需。
供写该路径到达调用时能提供的条件与资源；需写返回后确实使用的保证。两条路径能满足相同用途时合写。
调用者需要从当前函数取得的保障，应明确写在当前函数的公开正文中。
每份 spec 含 signature、pre_condition、post_condition。supplies 每项含 call_ids、condition、available、needed。
提交 supplies 时每个 required_call_id 恰好出现一次；同一 callee 的相同供需合写，保留各调用位置。
若调用位置已知而目标未决，写出当前位置实际提供与依赖的条件，并保留目标未决。
使用同版已发布内建规约；内建位置由工具绑定，缺口应保留并按其影响说明。
initial 首稿交 spec 和 supplies。可选 common_needs:[{kind:"definition|lemma|strategy",use,need,evidence:[{path,start,end}]}]，
仅在确实需要阶段三公共内容时填写。
own_spec 处理本函数正文的具体反馈，只交修订的 spec。确实无法单改正文时交 cannot_revise 及具体原因。
callee_question 处理下层对本函数编写的供需的质疑。核对原调用，可仅修改 spec、仅修改 supplies、都修改，
也可据已有条款解释质疑。upstream_change 核对已变更的上层供需或答复对正文和后续调用的影响，提交实际改动。
修订时省略的内容沿用本次输入。对收到的每项质疑或变化，以 answers:{"<feedback_id>":"处理结果与依据"} 按来源答复。
仅回答有证据支持已经处理的问题，保留仍缺的确切事实。"""

REVIEW = """为每个被审函数独立审核当前稿。只使用作者交付的固定材料和源码原文，本流程不补读。
initial 核对上层用法与当前实现；own_spec 核对返修；callee_question 核对下层质疑和答复；upstream_change 核对上层变化。
先假定作者明确列出的前提全部成立，再判断实现是否兑现公开承诺。前提尚待证不等于存在反例。
交稿动作统一为 {"tool":"finish","report":{"results":{"<function_id>":{"tag":"<输入 tag>","status":"approved"}}}}。
approved 仅交 tag、status：规约正确且必要保障均已落实。
conditional 交 tag、status、reason：在所列假设下规约正确，reason 指出哪项假设待证、支撑哪条承诺。
若全部待证条件仅来自直接下层供需，reason 以“仅待下层兑现：”开头；还有其他待证条件时不要使用此前缀。
blocked 交 tag、status、reason：即使全部所列前提成立仍有合法反例；reason 写合法输入或路径、实际结果及违反的必要承诺。
revise 交 tag、status、reason、feedback：问题可由作者处理。reason 写具体条款及反例或需要答复的问题，并关联受影响的顶层要求或实际入边需求、调用后的具体使用；先核对共享定义，不能因未重复措辞而退修。修改办法由作者决定。
feedback 仅含 [{kind,target_function_id,call_ids}]。kind=own_spec 指向当前函数，call_ids 可为空；kind=upstream 指向写供需的 caller，
call_ids 指明该 caller 到当前函数的调用位置。质疑上层供需有误用 revise；上层实际提供条件不清且会改变判断用 conditional 并附 upstream feedback。
只是等待直接下层兑现时，不发给上层。问题、反例和事实统一写在 reason；不交 evidence、local、issues、dependencies、guarantees 或 assumptions。
示例待定项：{"tag":"initial","status":"conditional","reason":"分配成功时存储长度待证，清零承诺依赖它。"}。
示例返修项：{"tag":"own_spec","status":"revise","reason":"合法失败路径返回 NULL，当前正文承诺总成功。",
"feedback":[{"kind":"own_spec","target_function_id":"当前函数ID","call_ids":[]}]}。
每项原样返回输入 tag。一次可提交部分结果；已接收项无需重交，只更正尚未接收的函数。"""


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
        raise ValueError("evidence must cite delivered source")
    for ref in value:
        if not isinstance(ref, dict) or ref.keys() != {"path", "start", "end"}:
            raise ValueError("evidence requires path, start and end")
        if (type(ref["start"]) is not int or type(ref["end"]) is not int
                or not 1 <= ref["start"] <= ref["end"]
                or not covers_interval(ref["path"], ref["start"], ref["end"], delivered)):
            raise ValueError("evidence must cite complete delivered lines")
    return value


def write_report(report, delivered, ids, outgoing=None, source=None):
    if not isinstance(report, dict) or set(report) - {"spec", "supplies", "common_needs"}:
        raise ValueError("write only the spec, supplies and optional common_needs")
    result = {"spec": spec(report.get("spec")), "supplies": [], "common_needs": []}
    supplies = report.get("supplies")
    if not isinstance(supplies, list):
        raise ValueError("supplies must be a list")
    seen = set()
    grouped = {}
    for row in supplies:
        if not isinstance(row, dict) or row.keys() != {"call_ids", "condition", "available", "needed"}:
            raise ValueError("invalid supply")
        keys = row["call_ids"]
        if (not isinstance(keys, list) or not keys or any(not isinstance(key, str) or key not in ids for key in keys)
                or len(keys) != len(set(keys)) or seen.intersection(keys)):
            raise ValueError("supplies must identify distinct direct call sites")
        seen.update(keys)
        terms = {key: text(row, key) for key in ("condition", "available", "needed")}
        if outgoing is None:
            result["supplies"].append({"call_ids": sorted(keys), **terms})
            continue
        for key in keys:
            site = outgoing[key]
            callee = site["callee"] or (site.get("callee_name") if site["kind"] == "external" else None) or key
            group = (site["kind"], callee, *terms.values())
            grouped.setdefault(group, {"call_ids": [], **terms})["call_ids"].append(key)
    for row in grouped.values():
        result["supplies"].append({**row, "call_ids": sorted(row["call_ids"])})
    if seen != set(ids):
        raise ValueError("supplies must cover every required_call_id")
    result["common_needs"] = common_needs(report, delivered)
    result["evidence"] = [source_ref(source if source is not None else delivered[0])]
    return result


def common_needs(report, delivered):
    needs = []
    for row in object_rows(report, "common_needs"):
        if (row.keys() != {"kind", "use", "need", "evidence"}
                or row["kind"] not in ("definition", "lemma", "strategy")):
            raise ValueError("invalid common need")
        needs.append({"kind": row["kind"], "use": text(row, "use"), "need": text(row, "need"),
                      "evidence": require_evidence(row["evidence"], delivered)})
    return needs


def source_ref(row):
    return {k: row[k] for k in ("path", "start", "end")}


def feedback_ids(task):
    return {key for row in task.get("feedback", ()) if (key := row.get("feedback_id")) is not None}


def checked_ids(value, allowed, label):
    if (not isinstance(value, list) or any(not isinstance(key, str) or key not in allowed for key in value)
            or len(set(value)) != len(value)):
        raise ValueError(f"{label} must identify distinct input IDs")
    return sorted(value)


def write_result(report, delivered, packet, record):
    task = packet["task"]
    tag = task["tag"]
    if tag == "initial":
        return write_report(report, delivered, packet["required_call_ids"], packet["outgoing"], packet["source"])
    report = report.copy()
    answers = report.pop("answers", {})
    answer = report.pop("answer", None)
    ids = feedback_ids(task)
    if not isinstance(answers, dict) or answers.keys() - ids:
        raise ValueError("answers must be keyed by an input feedback_id")
    result = {}
    if answer is not None:
        result["answer"] = text({"answer": answer}, "answer")
        if len(ids) == 1:
            key, = ids
            answers.setdefault(key, result["answer"])
        elif len(ids) > 1:
            raise ValueError("use answers to identify the separately resolved feedback")
    if answers:
        result["answers"] = {key: text(answers, key) for key in answers}
    if tag == "own_spec":
        if report.keys() == {"spec"}:
            return {**result, "spec": spec(report["spec"])}
        if report.keys() == {"cannot_revise"}:
            return {**result, "cannot_revise": text(report, "cannot_revise")}
        raise ValueError("own_spec may change only the spec")
    if set(report) - {"spec", "supplies", "common_needs"}:
        raise ValueError("feedback revision requires the resulting spec, supplies, or a sourced answer")
    if not report and not result:
        raise ValueError("feedback revision did not deliver a change or an answer")
    result["spec"] = spec(report.get("spec", record["spec"]))
    if "supplies" in report:
        draft = write_report(
            {"spec": result["spec"], "supplies": report["supplies"]},
            delivered, packet["required_call_ids"], packet["outgoing"], packet["source"],
        )
        result["supplies"] = draft["supplies"]
    if "common_needs" in report:
        result["common_needs"] = common_needs(report, delivered)
    return result


def object_rows(report, field):
    rows = report.get(field, [])
    if not isinstance(rows, list) or any(not isinstance(row, dict) for row in rows):
        raise ValueError(f"{field} must be a list of objects")
    return rows


def review_report(report, delivered, packet, versions, legacy=False):
    if not isinstance(report, dict):
        raise ValueError("result must be an object")
    status = report.get("status")
    if status not in ("approved", "conditional", "blocked", "revise"):
        raise ValueError("status must be approved, conditional, blocked or revise")
    extra = set(report) - {"status", "reason", "feedback"}
    if extra:
        raise ValueError(f"unexpected field(s): {', '.join(sorted(extra))}; put explanation in reason")
    result = {"status": status, "reason": "", "feedback": []}
    if status != "approved":
        result["reason"] = text(report, "reason")
    elif "reason" in report:
        result["reason"] = text(report, "reason")
    ident = packet["task"]["function_id"]
    incoming = packet["incoming"]
    for row in object_rows(report, "feedback"):
        if row.keys() != {"kind", "target_function_id", "call_ids"}:
            raise ValueError("feedback requires only kind, target_function_id and call_ids; explain in reason")
        kind, target = row["kind"], row["target_function_id"]
        keys = checked_ids(row["call_ids"], incoming.keys() | packet["outgoing"].keys(), "feedback.call_ids")
        if kind == "own_spec" and target == ident and status == "revise":
            scope = "spec"
        elif (kind == "upstream" and keys and status in ("revise", "conditional")
              and all(key in incoming and incoming[key]["caller"] == target for key in keys)):
            scope = "spec_and_supplies"
        else:
            raise ValueError("feedback must identify own_spec or the upstream caller and its incoming call_ids")
        result["feedback"].append({"kind": kind, "target_function_id": target, "call_ids": keys,
                                   "source_function_id": ident, "scope": scope,
                                   "nature": "unknown" if status == "conditional" else "error"})
    if status == "revise" and not result["feedback"]:
        raise ValueError("revise.feedback must identify a writer destination")
    return result


def supply_terms(row):
    return {key: row[key] for key in ("condition", "available", "needed")}


def upstream(incoming, records, task):
    explicit = task.get("incoming_supplies")
    versions = task.get("incoming_versions", {})
    rows = {}
    for key, site in incoming.items():
        if site["caller"] not in records:
            continue
        if explicit is None:
            caller = records[site["caller"]]
            supply = next((item for item in caller.get("supplies", ()) if key in item["call_ids"]), None)
        else:
            supply = explicit.get(key)
        rows[key] = {"caller": site["caller"], "location": site["location"], "supply": None}
        if supply is not None:
            terms = supply_terms(supply)
            version = digest(terms)
            if key in versions and versions[key] != version:
                raise ValueError("incoming supply revision does not match the delivered terms")
            rows[key].update(supply=terms, supply_version=version)
        else:
            if versions.get(key) is not None:
                raise ValueError("incoming supply revision has no delivered terms")
            rows[key].update(missing="上层尚未提供续用供需。", supply_version=None)
    return rows


def function_source(node, materials):
    loc = node["source"]
    path = materials.alias(node["library"], loc["path"])
    return materials.read(path, loc["line"], loc["end_line"], exact=True)


def make_packet(task, graph, records, materials, builtin):
    ident = task["function_id"]
    node = graph.nodes[ident]
    loc = node["source"]
    body = function_source(node, materials)
    path = body["path"]
    reads = [body]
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
    all_lines = materials.lines(path)
    for number, line in enumerate(all_lines[:loc["line"] - 1], 1):
        match = re.match(r"\s*#\s*define\s+([A-Za-z_]\w*)", line)
        if match and match.group(1) in names:
            end = number
            while all_lines[end - 1].endswith("\\") and end < len(all_lines):
                end += 1
            macros.append(materials.read(path, number, end))
    reads.extend(macros)
    for ref in records[ident].get("material_references", []):
        if ref.get("sha256", materials.digests.get(ref["path"])) != materials.digests.get(ref["path"]):
            raise ValueError(f"draft material snapshot changed: {ref['path']}")
        reads.append(materials.read(ref["path"], ref["start"], ref["end"], exact=True))
    inputs = upstream(incoming, records, task)
    model_task = {field: value for field, value in task.items() if field not in {"incoming_supplies", "incoming_versions"}}
    packet = {
        "task": model_task, "function": materials.function(node), "source": body, "source_end": loc["end_line"],
        "incoming": inputs, "outgoing": sites,
        "required_call_ids": sorted(outgoing.keys() - builtin["calls"].keys()),
        "compile_arguments": materials.compilation(node),
        "macro_source_candidates": macros, "declarations": declarations, "reuse_contracts": interfaces,
        "builtins": {key: value for key, value in builtin.items() if key != "rules"},
        "discovery_gaps": records[ident].get("discovery", {}).get("gaps", []),
    }
    record = records[ident]
    if record.get("compilation_contexts"):
        packet["compilation_contexts"] = record["compilation_contexts"]
    if task["tag"] != "initial" or task["kind"] == "review":
        supply = record["supplies"]
        packet.update(spec=record["spec"], fixed_supplies=supply)
        if task["kind"] != "review" and not task.get("feedback") and record.get("review") is not None:
            packet["finding"] = record["review"]
    else:
        supply = []
    versions = {
        "incoming_versions": {key: row["supply_version"] for key, row in inputs.items()},
        "outgoing_versions": {key: digest(supply_terms(row)) for row in supply for key in row["call_ids"]},
    }
    if "outgoing_versions" in task and task["outgoing_versions"] != versions["outgoing_versions"]:
        raise ValueError("outgoing supply revisions do not match the written terms")
    allowed = set(materials.paths) if task["kind"] != "review" else {
        path, *materials.top_level, *(row["path"] for row in interfaces.values()),
        *(row["location"]["path"] for row in inputs.values() if row["location"].get("path")),
        *(row["path"] for row in declarations.values()),
        *(alias for alias in materials.paths if alias.startswith(("background/", f"reference/{node['library']}/"))),
    }
    return packet, reads, allowed & materials.paths.keys(), versions


def execute_batch(tasks, graph, records, materials, builtins_by_ident, factory, *, timeout, max_chars=None,
                  on_action=None, on_partial=None, on_result=None, on_error=None, submission_errors=None):
    packets, rules, versions, base_reads = {}, {}, {}, {}
    reads, allowed, roles, component_members = [], set(), set(), set()
    top_level = [materials.read(path, 1, len(lines))
                 for path in materials.top_level if (lines := materials.lines(path))]
    reads.extend(top_level)
    for task in tasks:
        ident, kind = task["function_id"], task["kind"]
        if kind not in {"write", "revise", "review"} or ident in packets:
            raise ValueError("batch tasks must be distinct writing, revision or review targets")
        task = {**task, "tag": task.get("tag", "own_spec" if kind == "revise" else "initial")}
        if task["tag"] not in TAGS:
            raise ValueError("invalid stage-two role tag")
        roles.add("review" if kind == "review" else "write")
        component_members.update(task.get("component_members", ()))
        builtin = builtins_by_ident[ident]
        local, excerpts, paths, versions[ident] = make_packet(task, graph, records, materials, builtin)
        packets[ident] = local
        base_reads[ident] = list(top_level) + excerpts
        reads.extend(excerpts)
        allowed.update(paths)
        rules.update(builtin["rules"])
    if len(roles) != 1:
        raise ValueError("batch must dispatch exactly one writing or review role")
    role, = roles
    group_context = {}
    for peer in sorted(component_members - packets.keys()):
        if peer not in records:
            continue
        node = graph.nodes[peer]
        body = function_source(node, materials)
        group_context[peer] = {"source": body, "function": materials.function(node),
                               "outgoing": graph.outgoing[peer], "spec": records[peer].get("spec"),
                               "supplies": records[peer].get("supplies", [])}
        reads.append(body)
        allowed.add(body["path"])
    lead = next(iter(packets))
    shared = {"top_level": top_level, "configuration": materials.stage1["configuration"]}
    if group_context:
        shared["component_context"] = group_context
    if len(packets) == 1:
        local = packets[lead]
        packet = {**local, **shared, "builtins": {**local["builtins"], "rules": rules}}
    else:
        profiles = {}
        for local in packets.values():
            for profile in local["compile_arguments"]["profiles"]:
                profiles[profile["profile_id"]] = profile.pop("arguments")
        packet = {**shared, "builtin_rules": rules, "compile_profiles": profiles, "tasks": list(packets.values())}

    contexts = {ident: list(records[ident].get("compilation_contexts", [])) for ident in packets}
    def read_config(action):
        ident = action.get("function_id", lead if len(packets) == 1 else None)
        if ident not in packets and ident not in group_context:
            raise ValueError("compilation context needs the function_id of a supplied member")
        response = materials.compilation_detail(graph.nodes[ident], action)
        if ident in contexts:
            contexts[ident].append({"request": action, "response": response})
        return response

    # Excerpts shared by multiple drafts occur once in the packet.
    present = set()
    def find_refs(value):
        if isinstance(value, dict):
            if {"path", "start", "end", "text"} <= value.keys():
                present.add((value["path"], value["start"], value["end"]))
            for child in value.values():
                find_refs(child)
        elif isinstance(value, list):
            for child in value:
                find_refs(child)
    find_refs(packet)
    extras = {}
    for excerpt in reads:
        key = (excerpt["path"], excerpt["start"], excerpt["end"])
        if key not in present:
            extras[key] = excerpt
    if extras:
        packet["shared_source_materials"] = list(extras.values())
    prompt = (REVIEW if role == "review" else WRITE) + "\n" + BATCH + (CONFIG if role != "review" else "") + "\n" + GUIDE
    fingerprint = digest({"packet": packet, "prompt": prompt})
    accepted, paused = {}, {}
    attempts = {ident: (submission_errors or {}).get(ident, 0) for ident in packets}
    consulted = {}
    last_delivered = list(reads)

    def metadata(delivered):
        supplemental = delivered[len(reads):]
        by_function = {}
        for ident in packets:
            refs = {}
            for row in base_reads[ident] + supplemental:
                ref = source_ref(row)
                key = (ref["path"], ref["start"], ref["end"])
                refs[key] = {**ref, "sha256": materials.digests[ref["path"]]}
            by_function[ident] = list(refs.values())
        for row in delivered:
            ref = source_ref(row)
            consulted[(ref["path"], ref["start"], ref["end"])] = ref
        paths = sorted({ref["path"] for ref in consulted.values()})
        references = [{**ref, "sha256": materials.digests[ref["path"]]} for ref in consulted.values()]
        inputs = {ident: {**entry, "inputs_sha256": fingerprint,
                           "consulted_materials": sorted({ref["path"] for ref in by_function[ident]}),
                           "material_references": by_function[ident]} for ident, entry in versions.items()} if role == "review" else {}
        return {"inputs_sha256": fingerprint, "consulted_materials": paths,
                "material_references": references, "material_references_by_function": by_function,
                "compilation_contexts_by_function": contexts, "review_inputs": inputs, "telemetry": {}}

    def validate(report, delivered):
        last_delivered[:] = delivered
        envelope_error = None
        remaining = packets.keys() - accepted.keys() - paused.keys()
        if not isinstance(report, dict):
            envelope_error = "report must be an object containing results"
            rows = None
            legacy = False
        else:
            legacy = role == "write" and "results" not in report and len(packets) == 1
            rows = {lead: report} if legacy else report.get("results")
            if not isinstance(rows, dict):
                envelope_error = "report.results must be keyed by function ID"
        if envelope_error:
            # An envelope omission has a unique owner only in a singleton remainder.
            if len(remaining) != 1:
                raise ValueError(envelope_error)
            only, = remaining
            rows = {only: None}
        unknown = rows.keys() - packets.keys()
        values, errors = {}, {}
        info = metadata(delivered)
        for ident, row in rows.items():
            if ident not in packets or ident in accepted or ident in paused:
                continue
            local = packets[ident]
            try:
                if envelope_error:
                    raise ValueError(envelope_error)
                if not isinstance(row, dict):
                    raise ValueError("result must be an object")
                tag = local["task"]["tag"]
                if row.get("tag", tag if legacy else None) != tag:
                    raise ValueError("tag must equal the dispatched tag")
                body = {key: item for key, item in row.items() if key != "tag"}
                value = (review_report(body, delivered, local, versions[ident]) if role == "review"
                         else write_result(body, delivered, local, records[ident]))
                values[ident] = {"tag": tag, **value}
                accepted[ident] = values[ident]
            except (KeyError, ValueError, TypeError) as exc:
                attempts[ident] += 1
                errors[ident] = {"kind": "submission_format", "error": f"{ident}: {exc}",
                                 "attempts": attempts[ident], "paused": attempts[ident] >= 3}
                if errors[ident]["paused"]:
                    paused[ident] = errors[ident]
                if on_error:
                    on_error(ident, errors[ident])
        if on_result:
            for ident, value in values.items():
                on_result(ident, value, {**info, "material_references": info["material_references_by_function"][ident],
                                         "review_inputs": info["review_inputs"].get(ident, {})})
        if on_partial and (values or errors):
            on_partial({**info, "values": values, "format_errors": errors})
        pending = sorted(packets.keys() - accepted.keys() - paused.keys())
        if not pending:
            return accepted
        detail = {"accepted": sorted(accepted), "errors": errors, "paused": paused, "pending": pending,
                  "instruction": "submit results only for pending function IDs; accepted results are saved"}
        detail["error"] = "; ".join(row["error"] for row in errors.values()) or "results still pending"
        if unknown:
            detail["error"] += f"; unknown function IDs: {sorted(unknown)}"
        return PendingReport(detail)

    values, telemetry = request(factory(role, lead), prompt, packet, materials, validate,
                                timeout=timeout, initial_reads=reads, allowed_paths=allowed,
                                on_action=on_action, tools={"get_compilation_context": read_config} if role != "review" else {},
                                allow_material_tools=role != "review", max_rounds=max(12, len(packets) * 4 + 3))
    info = metadata(last_delivered)
    return {**info, "values": values, "telemetry": telemetry, "format_errors": paused, "errors": paused}


def execute(task, graph, records, materials, builtin, factory, *, timeout, max_chars=None, on_action=None):
    """Run a singleton role task with the batch exchange."""
    ident = task["function_id"]
    result = execute_batch([task], graph, records, materials, {ident: builtin}, factory,
                           timeout=timeout, on_action=on_action)
    return {**result, "value": result["values"][ident]}
