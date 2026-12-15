"""Unified writing and fixed-material forward review of frozen components."""
from copy import deepcopy
from pathlib import Path

from stage2.exchange import PendingReport, request
from stage2.inputs import digest
from .history import history_context, read_history
from stage2.roles import TAGS, CONFIG, common_needs, feedback_ids, make_packet as function_packet, object_rows, source_ref, spec, text

GUIDE = Path(__file__).resolve().parents[1].joinpath('stage2', 'AGENTS.md').read_text(encoding='utf-8').split('正向审核统一交')[0]
DELEGATION = '主角色可按需委派助手；助手共享本次预算和材料权限，主角色负责唯一最终 JSON。审核助手也只能使用同一份固定材料，不得补读。'
WRITE = '''为一个强连通分量统一起草或修订中文自然语言规约，单成员也走同一入口。
从本次顶层需求及范围内入边的实际用途出发，保留各入口适用条件，协调所有成员及组内调用；组内互引不能证明保障。
verification_scope 标记本次选中函数；incoming 的 analysis_scope=outside_run 仅是图背景，不产生额外入口需求。范围内缺失供给仍待证，不可当作不可达或任意输入。公开 API 身份不自动要求通用契约。
报告直接包含 component_id、原样 tag、specs（成员 ID 到 signature/pre_condition/post_condition 的映射）、supplies。
supplies 每项为 {call_id,condition,available,needed}，涵盖 required_call_ids（组内与出组调用）。
供写到达调用时提供的资源和条件；需写调用后实际使用的保证。内建操作使用按编译配置绑定的已发布规则，缺口说明其影响。
initial 交所有成员和全部供需。own_spec 按具体反例修正成员正文及受影响供需；callee_question 核对下层质疑并修订或答复；
upstream_change 对照旧入口与新入口要求或上层答复更新受影响条款及后续调用。
若本轮收到多个上层答复，逐项核对其对应的 feedback_id、call_ids、供需版本与适用入口；部分问题得到回答不代表其他问题已解决。恢复任务只表示获得了待检查材料，不表示接受了答复中的条件或结论。
任务中保留的本组修订事项与上层提问分别处理；即使上层无新材料，仍检查哪些本组错误可以修正。确实依赖缺失事实而无法修正的事项，说明依赖并保留缺口，不能虚构前提。
修订可只交 specs 中改变的成员以及 supplies 中改变的 call_id，省略部分沿用原稿。
对收到的反馈可交 answers:{feedback_id:处理结果与依据}；只回答已有证据支持的问题。
answers 按反馈 ID 局部更新，省略或空对象保留 task.active_answers。若本次修改使旧答复失效，必须更新该答复或交 withdrawn_answers:{feedback_id:撤回原因}；同一 ID 不能同时更新和撤回。撤回只撤销答复，不关闭原问题。
可选 common_needs:[{kind:definition|lemma|strategy,use,need,evidence:[{path,start,end}]}]。
修订时 common_needs 只交新增或更新条目。更新已有条目时加 replace_index，指向输入中该条目从 0 开始的位置；省略或交空列表会保留已有条目。
必要但待证的保障写明假设、来源及影响，不能用组内循环引用当证明。
顶层验证范围、输入约定、配置和环境假设不能因反馈自动改变；内部 spec 可以随当前全部入边修订。
处理缺口时先判断事实是否已由前提或调用前代码建立；已成立则补供给，尚待前序调用建立则写明确子义务，不得先放入 available。
无法建立时保留缺口；不把下层建议直接变成上层前置条件。修改范围的建议单独交 contract_proposals:[{reason,proposed_change,affected_requirement}]，不在当前稿自动采用。
history 中的问题用 issue_answers:{issue_id:处理结果与依据} 答复；作者不能关闭问题。新子义务必须关联实际调用和原需求，不能任意转派。
修改可附 change_reason；确认原稿覆盖新供需时可只交 no_change_reason，说明为何无需改写。
可用 get_history(offset,limit) 查看本组历史索引，get_history(snapshot_id) 读取完整旧稿。历史是待核对的记录，不是当前事实。

'''
REVIEW = '''统一审核整个强连通分量，只交一个带 component_id 和原样 tag 的结论，不按成员独立交稿。
只用当前稿作者保存的同一份材料，不补读，不查询编译配置。
所有 tag 先核对当前承诺是否来自本次顶层需求或范围内入边；再完整审核对应入口用途、成员规约与实现、组内一致性及调用供需，包括未修改而沿用的内容。范围外调用仅为背景。
own_spec 还须核对原反例和修订依据；callee_question 还须核对原问题、答复和供需实际变化；upstream_change 还须核对新用法及其影响。这些重点不能替代完整审核。
当前材料中仍未解决的问题必须继续纳入整体结论，认为已解决时说明依据；局部问题得到回答不能据此判整个函数组 approved。
若本组修订与上层提问同时存在，分别核对。上层没有答案不能取消本组修订；本组错误修正也不能关闭仍未解决的上层缺口。
先假定列明前提成立再判断必要承诺；组内相互引用不能证明保障。
报告为 {component_id,tag,status,reason,feedback}。approved 表示必要条件均落实；
conditional 的 reason 指出待证条件及影响的入口，普通待定结束本轮；仅待直接下层兑现时 reason 以“仅待下层兑现：”开头。
revise 的 reason 指出可纠正的具体条款及反例；feedback:[{kind:own_spec,target_component_id:本组ID,call_ids:[]}]。
blocked 给出前提成立仍违反必要承诺的合法输入或路径、实际结果及违反的承诺。
上层供需可纠正的问题可用 feedback kind=upstream，target_component_id 指上层组，call_ids 限其进入本组的调用。
跨组质疑仅限外部可提供且会改变判断的新事实，使用同一个 feedback 数组中的 upstream 项，reason 写明所缺外部事实。
没有新事实的普通待定不发质疑。不得因缺少证明直接判 blocked；blocked 必须有满足当前完整入口条件的实现反例。
新发现的问题交 issues:[{requirement,call_ids,kind,reason}]，kind 为 spec_error（稿件错误）、proof_gap（未完成义务）或 counterexample（实现反例）。requirement 指明顶层材料中的具体要求或范围内入边 call_id 及其 needed；reason 说明缺失性质影响的实际续用和为何现有条款/共享定义不能满足，不能只重述新性质；call_ids 只列本组相关调用，无具体调用时为 []。
对 history.open_issues 中每个问题必须交 issue_updates:[{issue_id,status,reason}]，status 为 open/resolved/not_applicable。关闭必须给证据；not_applicable 可因合法的输入版本变化，或核对既有基线后证实原反馈不属于必要需求，须说明依据与范围内用途仍被覆盖。不能靠缩小顶层范围消除问题。
复现已有问题用 issue_updates，不重复新建；历史关闭的问题也可用 status=open 重开。approved 不允许保留开放问题。
跨组反馈必须用 issue_id 关联已有问题，或 issue_index 关联本次 issues 的从 0 开始的下标；每项至多一种关联。缺口要指向原需求，不得自动强化上层契约。
contract_proposals 只是建议，不能当成已经接受的前提；写作答复不代表问题已经解决。
完整审核必须检查 task.active_answers 中全部有效答复，包括此前保留且本轮未修改的答复。核对它们与当前 spec、输入版本、代码及供需是否一致。无依据或已失效的答复应要求作者更新或撤回，不能因其在旧稿出现过就认可。
可用 get_history(offset,limit) 查看本组历史索引，get_history(snapshot_id) 核对旧稿；这不是补读源码。旧审核不能替代当前完整审核。

'''


def component_members(task, graph):
    members = list(graph.groups[task['component_id']])
    if 'members' in task and set(task['members']) != set(members):
        raise ValueError('task members differ from frozen component')
    return members


def supply_patch(rows, required):
    if not isinstance(rows, list):
        raise ValueError('supplies must be a list')
    result, seen = [], set()
    for row in rows:
        if not isinstance(row, dict) or row.keys() != {'call_id', 'condition', 'available', 'needed'}:
            raise ValueError('supply requires call_id, condition, available and needed')
        key = row['call_id']
        if not isinstance(key, str) or key not in required or key in seen:
            raise ValueError('supplies must identify distinct required call IDs')
        seen.add(key)
        result.append({'call_id': key, **{field: text(row, field) for field in ('condition', 'available', 'needed')}})
    return result


def revised_needs(report, previous, delivered):
    merged = list(previous)
    replaced = set()
    additions = []
    for row in object_rows(report, 'common_needs'):
        fields = dict(row)
        index = fields.pop('replace_index', None)
        change, = common_needs({'common_needs': [fields]}, delivered)
        if 'replace_index' in row:
            if type(index) is not int or not 0 <= index < len(previous) or index in replaced:
                raise ValueError('replace_index must refer to a distinct existing common need')
            merged[index] = change
            replaced.add(index)
        else:
            additions.append(change)
    for change in additions:
        if change not in merged:
            merged.append(change)
    return merged


def write_report(report, task, record, members, required, delivered):
    if set(report) - {'component_id', 'tag', 'specs', 'supplies', 'answers', 'common_needs', 'cannot_revise', 'issue_answers', 'change_reason', 'no_change_reason', 'contract_proposals', 'withdrawn_answers'}:
        raise ValueError('unexpected component writer fields')
    specs = report.get('specs', {})
    if not isinstance(specs, dict) or specs.keys() - set(members):
        raise ValueError('specs must be keyed by component member ID')
    patch = {key: spec(value) for key, value in specs.items()}
    supplies = supply_patch(report.get('supplies', []), required)
    merged_specs = {**record.get('specs', {}), **patch}
    merged_supplies = {row['call_id']: row for row in record.get('supplies', [])}
    merged_supplies.update({row['call_id']: row for row in supplies})
    if set(merged_specs) != set(members) or set(merged_supplies) != set(required):
        raise ValueError('complete draft must cover all members and required call IDs')
    merged_specs = {key: spec(value) for key, value in merged_specs.items()}
    complete = supply_patch(list(merged_supplies.values()), required)
    if task['tag'] == 'initial' and (set(patch) != set(members) or {row['call_id'] for row in supplies} != set(required)):
        raise ValueError('initial draft must supply every member and required call ID')
    answers = report.get('answers', {})
    if not isinstance(answers, dict) or answers.keys() - feedback_ids(task):
        raise ValueError('answers must identify input feedback IDs')
    answers = {key: text(answers, key) for key in answers}
    withdrawn = report.get('withdrawn_answers', {})
    active_answers = task.get('active_answers', {})
    if not isinstance(withdrawn, dict) or withdrawn.keys() - active_answers.keys():
        raise ValueError('withdrawn_answers must identify active answers')
    if withdrawn.keys() & answers.keys():
        raise ValueError('cannot update and withdraw the same answer')
    withdrawn = {key: text(withdrawn, key) for key in withdrawn}
    issue_answers = report.get('issue_answers', {})
    if not isinstance(issue_answers, dict) or issue_answers.keys() - record.get('issues', {}).keys():
        raise ValueError('issue_answers must identify existing issues')
    issue_answers = {key: text(issue_answers, key) for key in issue_answers}
    metadata = {key: text(report, key) for key in ('change_reason', 'no_change_reason') if key in report}
    proposals = report.get('contract_proposals', [])
    if not isinstance(proposals, list):
        raise ValueError('contract_proposals must be a list')
    for proposal in proposals:
        if not isinstance(proposal, dict) or proposal.keys() != {'reason', 'proposed_change', 'affected_requirement'}:
            raise ValueError('contract proposal requires reason, proposed_change, affected_requirement')
    proposals = [{key: text(proposal, key) for key in proposal} for proposal in proposals]
    if 'no_change_reason' in metadata and (patch or supplies):
        raise ValueError('no_change_reason cannot accompany a spec or supply patch')
    previous = record.get('common_needs', [])
    needs = (common_needs(report, delivered) if task['tag'] == 'initial'
             else revised_needs(report, previous, delivered))
    if 'no_change_reason' in metadata and needs != previous:
        raise ValueError('no_change_reason cannot change common_needs')
    if task['tag'] != 'initial' and not (patch or supplies or answers or needs != previous or report.get('cannot_revise') or issue_answers or metadata.get('no_change_reason') or proposals or withdrawn):
        raise ValueError('revision must contain a patch or an answer')
    result = {'specs': merged_specs, 'supplies': sorted(complete, key=lambda row: row['call_id']),
              'common_needs': needs}
    result.update(metadata)
    if issue_answers:
        result['issue_answers'] = issue_answers
    if proposals:
        result['contract_proposals'] = proposals
    if answers:
        result['answers'] = answers
    if withdrawn:
        result['withdrawn_answers'] = withdrawn
    if 'cannot_revise' in report:
        result['cannot_revise'] = text(report, 'cannot_revise')
    return result


def review_report(report, task, graph, members, record=None):
    if set(report) - {'component_id', 'tag', 'status', 'reason', 'feedback', 'issues', 'issue_updates'}:
        raise ValueError('unexpected component review fields; explain in reason')
    status = report.get('status')
    if status not in {'approved', 'conditional', 'revise', 'blocked'}:
        raise ValueError('invalid review status')
    reason = text(report, 'reason') if status != 'approved' or 'reason' in report else ''
    cid = task['component_id']
    incoming = {key: site for member in members for key, site in graph.incoming[member].items() if site['caller'] not in members}
    outgoing = {key: site for member in members for key, site in graph.outgoing[member].items() if site['callee'] not in members}
    owner = {member: group for group, ids in graph.groups.items() for member in ids}
    feedback = report.get('feedback', [])
    if not isinstance(feedback, list):
        raise ValueError('feedback must be a list')
    normalized = []
    for row in feedback:
        if not isinstance(row, dict) or not {'kind', 'target_component_id', 'call_ids'} <= row.keys() or row.keys() - {'kind', 'target_component_id', 'call_ids', 'issue_id', 'issue_index'}:
            raise ValueError('feedback requires kind, target_component_id and call_ids')
        keys, target = row['call_ids'], row['target_component_id']
        if not isinstance(keys, list) or any(not isinstance(key, str) for key in keys) or len(keys) != len(set(keys)):
            raise ValueError('feedback call_ids must be distinct IDs')
        if row['kind'] == 'own_spec' and target == cid and status == 'revise':
            if set(keys) - {key for member in members for key in graph.outgoing[member]}:
                raise ValueError('own feedback calls must belong to this component')
        elif (row['kind'] == 'upstream' and status in {'conditional', 'revise'} and keys
              and all(key in incoming and owner.get(incoming[key]['caller']) == target for key in keys)):
            pass
        else:
            raise ValueError('feedback must target this component or its actual upstream component')
        normalized.append({**row, 'call_ids': sorted(keys), 'source_component_id': cid, 'tag': task['tag']})
    if status == 'revise' and not normalized:
        raise ValueError('revise requires feedback identifying a writer destination')
    existing = (record or {}).get('issues', {})
    updates, addressed = [], set()
    for update in object_rows(report, 'issue_updates'):
        if update.keys() != {'issue_id', 'status', 'reason'}:
            raise ValueError('issue update requires issue_id, status, reason')
        key = text(update, 'issue_id')
        if key not in existing or key in addressed or update['status'] not in {'open', 'resolved', 'not_applicable'}:
            raise ValueError('issue update must identify a distinct existing issue and valid status')
        addressed.add(key)
        updates.append({**update, 'reason': text(update, 'reason')})
    open_ids = {key for key, value in existing.items() if value.get('status', 'open') == 'open'}
    if open_ids - addressed:
        raise ValueError('all open issues require explicit issue_updates: ' + ', '.join(sorted(open_ids - addressed)))
    issues = []
    for issue in object_rows(report, 'issues'):
        if issue.keys() != {'requirement', 'call_ids', 'kind', 'reason'}:
            raise ValueError('new issue requires requirement, call_ids, kind, reason')
        keys = issue['call_ids']
        related = {key for member in members for key in (*graph.incoming[member], *graph.outgoing[member])}
        if (not isinstance(keys, list) or any(not isinstance(k, str) or k not in related for k in keys)
                or len(keys) != len(set(keys)) or issue['kind'] not in {'spec_error', 'proof_gap', 'counterexample'}):
            raise ValueError('issue must identify related calls and valid kind')
        issues.append({**issue, 'requirement': text(issue, 'requirement'), 'reason': text(issue, 'reason')})
    if status == 'approved' and (issues or any(u['status'] == 'open' for u in updates)):
        raise ValueError('approved cannot retain open issues')
    for item in normalized:
        if 'issue_id' in item and 'issue_index' in item:
            raise ValueError('feedback must use at most one issue reference')
        if 'issue_id' in item and item['issue_id'] not in existing:
            raise ValueError('feedback issue_id must identify an existing issue')
        if 'issue_index' in item and (type(item['issue_index']) is not int or not 0 <= item['issue_index'] < len(issues)):
            raise ValueError('feedback issue_index must identify a new issue')
        linked = (existing[item['issue_id']] if 'issue_id' in item else
                  issues[item['issue_index']] if 'issue_index' in item else None)
        if linked and linked.get('call_ids') and set(item['call_ids']) - set(linked['call_ids']):
            raise ValueError('feedback calls must belong to its issue')
        if 'issue_id' in item:
            issue_status = next((u['status'] for u in updates if u['issue_id'] == item['issue_id']),
                                existing[item['issue_id']].get('status', 'open'))
            if issue_status != 'open':
                raise ValueError('cannot dispatch a closed issue')
    return {'status': status, 'reason': reason, 'feedback': normalized, 'issues': issues, 'issue_updates': updates}


def make_packet(task, graph, records, materials, builtins_by_ident):
    members = component_members(task, graph)
    record = records.get(task['component_id'], {})
    functions = {}
    for row in records.values():
        for ident, body in row.get('specs', {}).items():
            functions[ident] = {'spec': body, 'supplies': [
                {'call_ids': [supply['call_id']], **{k: supply[k] for k in ('condition', 'available', 'needed')}}
                for supply in row.get('supplies', []) if supply['call_id'] in graph.outgoing[ident]]}
    for ident in members:
        functions.setdefault(ident, {})
    top = [materials.read(path, 1, len(materials.lines(path))) for path in materials.top_level if materials.lines(path)]
    reads, locals_, profiles, rules, required = list(top), {}, {}, {}, []
    owners = {ident: cid for cid, row in records.items()
              for ident in row.get("members", graph.groups.get(cid, []))}
    # Keep pending in-scope callers visible even before their first draft.
    for ident in owners:
        functions.setdefault(ident, {})
    for ident in members:
        local, excerpts, _, _ = function_packet(
            {**{k: task[k] for k in ('incoming_supplies', 'incoming_versions') if k in task}, 'function_id': ident, 'kind': 'write', 'tag': 'initial'}, graph, functions, materials, builtins_by_ident[ident])
        local.pop('task')
        # Out-of-run graph edges are context, never implicit public-entry demands.
        for call_id, site in graph.incoming[ident].items():
            if site['caller'] not in owners:
                local['incoming'][call_id] = {
                    'caller': site['caller'], 'location': site['location'],
                    'supply': None, 'supply_version': None,
                    'context_only': True,
                }
        for call_id, site in local['incoming'].items():
            site['caller_component_id'] = owners.get(site['caller'])
            site['analysis_scope'] = 'in_scope' if site['caller'] in owners else 'outside_run'
        for call_id, site in local['outgoing'].items():
            site['callee_component_id'] = owners.get(graph.outgoing[ident][call_id].get('callee'))

        for profile in local['compile_arguments']['profiles']:
            profiles[profile['profile_id']] = profile.pop('arguments')
        local['discovery_gaps'] = [row for row in getattr(graph, 'coverage_gaps', []) if row.get('caller') == ident]
        locals_[ident] = local
        reads.extend(excerpts)
        required.extend(local['required_call_ids'])
        rules.update(builtins_by_ident[ident]['rules'])
    for ref in record.get('material_references', []):
        if ref.get('sha256') != materials.digests.get(ref['path']):
            raise ValueError('draft material snapshot changed')
        reads.append(materials.read(ref['path'], ref['start'], ref['end'], exact=True))
    packet = {'task': deepcopy(task), 'component_id': task['component_id'], 'members': locals_,
              'verification_scope': {'selected_function_ids': sorted(owners),
                                     'entry_policy': 'explicit_top_level_and_in_scope_call_demands'},
              'top_level': top, 'configuration': materials.stage1['configuration'], 'compile_profiles': profiles,
              'builtin_rules': rules, 'required_call_ids': sorted(required), 'specs': record.get('specs', {}),
              'supplies': record.get('supplies', []), 'compilation_contexts': record.get('compilation_contexts', [])}
    present = set()
    def find(value):
        if isinstance(value, dict):
            if {'path', 'start', 'end', 'text'} <= value.keys():
                present.add((value['path'], value['start'], value['end']))
            for child in value.values():
                find(child)
        elif isinstance(value, list):
            for child in value:
                find(child)
    find(packet)
    extras = {(row['path'], row['start'], row['end']): row for row in reads
              if (row['path'], row['start'], row['end']) not in present}
    if extras:
        packet['source_materials'] = list(extras.values())
    return packet, reads


def material_snapshot(value, materials, restore=False):
    """Persist excerpt references, keeping source bodies in the pinned snapshot."""
    if isinstance(value, dict):
        if {'path', 'start', 'end'} <= value.keys() and ('text' in value or 'sha256' in value):
            if restore:
                if value.get('sha256') != materials.digests.get(value['path']):
                    raise ValueError('draft material snapshot changed')
                return materials.read(value['path'], value['start'], value['end'], exact=True)
            return {**source_ref(value), 'sha256': materials.digests[value['path']]}
        return {key: material_snapshot(child, materials, restore) for key, child in value.items()}
    if isinstance(value, list):
        return [material_snapshot(child, materials, restore) for child in value]
    return deepcopy(value)


def execute(task, graph, records, materials, builtins_by_ident, factory, *, timeout, max_chars=None, on_action=None):
    task = {**task, 'tag': task.get('tag', 'initial')}
    if task['tag'] not in TAGS or task['kind'] not in {'write', 'review'}:
        raise ValueError('invalid component role or tag')
    cid, role = task['component_id'], task['kind']
    members, record = component_members(task, graph), records.get(cid, {})
    if role == 'review' and record.get('material_packet'):
        packet = material_snapshot(record['material_packet'], materials, restore=True)
        reads = []
        for ref in record.get('material_references', []):
            if ref.get('sha256') != materials.digests.get(ref['path']):
                raise ValueError('draft material snapshot changed')
            reads.append(materials.read(ref['path'], ref['start'], ref['end'], exact=True))
        packet.update(task=deepcopy(task), specs=record['specs'], supplies=record['supplies'],
                      compilation_contexts=deepcopy(record.get('compilation_contexts', [])))
        base = set()
        def find(value):
            if isinstance(value, dict):
                if {'path', 'start', 'end', 'text'} <= value.keys():
                    base.add((value['path'], value['start'], value['end']))
                for child in value.values():
                    find(child)
            elif isinstance(value, list):
                for child in value:
                    find(child)
        find(packet)
        extra = [r for r in reads if (r['path'], r['start'], r['end']) not in base]
        if extra:
            packet.setdefault('source_materials', []).extend(extra)
    else:
        packet, reads = make_packet(task, graph, records, materials, builtins_by_ident)
    packet['common_needs'] = record.get('common_needs', [])
    packet['history'] = history_context(record)
    if role == 'review':
        # Review must cover the entire candidate, including retained patch fields.
        write_report({'component_id': cid, 'tag': 'initial', 'specs': record.get('specs', {}),
                      'supplies': record.get('supplies', [])},
                     {**task, 'tag': 'initial'}, {}, members, packet['required_call_ids'], reads)
    contexts, last_delivered = deepcopy(record.get('compilation_contexts', [])), list(reads)
    def config(action):
        ident = action.get('function_id', members[0] if len(members) == 1 else None)
        if ident not in members:
            raise ValueError('compilation context requires a component member function_id')
        response = materials.compilation_detail(graph.nodes[ident], action)
        contexts.append({'function_id': ident, 'request': deepcopy(action), 'response': response})
        return response
    initial_parts = {'specs': {}, 'supplies': {}}
    correction_rounds = 0
    def validate(report, delivered):
        nonlocal correction_rounds
        if not isinstance(report, dict) or report.get('component_id') != cid or report.get('tag') != task['tag']:
            raise ValueError('report component_id and tag must equal dispatched values')
        last_delivered[:] = delivered
        if role == 'write' and task['tag'] == 'initial':
            errors = []
            for key in set(report) - {'component_id', 'tag', 'specs', 'supplies', 'common_needs', 'change_reason', 'contract_proposals'}:
                errors.append(f'unexpected field: {key}')
            initial_parts.setdefault('metadata', {}).update({key: deepcopy(report[key]) for key in
                                                            ('change_reason', 'contract_proposals') if key in report})
            specs = report.get('specs', {})
            if not isinstance(specs, dict):
                errors.append('specs must be a member map')
            else:
                for ident, body in specs.items():
                    try:
                        if ident not in members:
                            raise ValueError('unknown member ID')
                        initial_parts['specs'][ident] = spec(body)
                    except (TypeError, ValueError) as exc:
                        errors.append(f'{ident}: {exc}')
            supplies = report.get('supplies', [])
            if not isinstance(supplies, list):
                errors.append('supplies must be a list')
            else:
                seen = set()
                for row in supplies:
                    try:
                        supply, = supply_patch([row], packet['required_call_ids'])
                        if supply['call_id'] in seen:
                            raise ValueError('duplicate call ID')
                        seen.add(supply['call_id'])
                        initial_parts['supplies'][supply['call_id']] = supply
                    except (TypeError, ValueError) as exc:
                        errors.append(str(exc))
            if 'common_needs' in report:
                try:
                    new_needs = common_needs(report, delivered)
                    accepted = initial_parts.setdefault('common_needs', [])
                    for need in new_needs:
                        if need not in accepted:
                            accepted.append(need)
                except (TypeError, ValueError) as exc:
                    errors.append(str(exc))
            missing_members = sorted(set(members) - initial_parts['specs'].keys())
            missing_calls = sorted(set(packet['required_call_ids']) - initial_parts['supplies'].keys())
            if errors or missing_members or missing_calls:
                correction_rounds += 1
                if correction_rounds >= 3:
                    raise ValueError('component draft remains invalid after three corrections: ' + '; '.join(errors))
                return PendingReport({'accepted_members': sorted(initial_parts['specs']),
                                      'accepted_call_ids': sorted(initial_parts['supplies']),
                                      'pending_members': missing_members, 'pending_call_ids': missing_calls,
                                      'errors': errors, 'instruction': 'saved valid fields; submit only missing or corrected members/calls'})
            complete = {**initial_parts.get('metadata', {}), **report, 'specs': initial_parts['specs'], 'supplies': list(initial_parts['supplies'].values()),
                        'common_needs': initial_parts.get('common_needs', [])}
            body = write_report(complete, task, record, members, packet['required_call_ids'], delivered)
        else:
            if role == 'review' and task.get('history_protocol') == 1 and report.get('status') != 'approved':
                remaining = any(item.get('status') == 'open' for item in report.get('issue_updates', []) if isinstance(item, dict))
                if not report.get('issues') and not remaining:
                    raise ValueError('nonapproved review requires a new issue or an explicitly retained open issue')
            body = (review_report(report, task, graph, members, record) if role == 'review' else
                    write_report(report, task, record, members, packet['required_call_ids'], delivered))
        if role == 'review' and task.get('history_protocol') == 1:
            for item in body['feedback']:
                if item['kind'] == 'upstream' and not ({'issue_id', 'issue_index'} & item.keys()):
                    raise ValueError('upstream feedback must reference an existing or newly reported issue')
        if role == 'review' and task.get('history_protocol') == 1 and body['status'] == 'blocked':
            examples = [issue for issue in body['issues'] if issue['kind'] == 'counterexample']
            examples.extend(record['issues'][u['issue_id']] for u in body['issue_updates']
                            if u['status'] == 'open' and record['issues'][u['issue_id']].get('kind') == 'counterexample')
            if not examples:
                raise ValueError('blocked requires an open counterexample, not just a proof gap')
        return {'component_id': cid, 'tag': task['tag'], **body}
    prompt = (WRITE + CONFIG if role == 'write' else REVIEW) + '\n' + GUIDE + '\n' + DELEGATION
    fingerprint = digest({'packet': packet, 'prompt': prompt})
    value, telemetry = request(factory(role, cid), prompt, packet, materials, validate, timeout=timeout,
                               initial_reads=reads, allowed_paths=materials.paths, on_action=on_action,
                               tools={**({'get_compilation_context': config} if role == 'write' else {}),
                                      'get_history': lambda action: read_history(record, action)},
                               read_only_tools={'get_history'},
                               allow_material_tools=role == 'write', max_rounds=max(12, len(members) * 4 + 3))
    references = {}
    for row in last_delivered:
        ref = source_ref(row)
        references[(ref['path'], ref['start'], ref['end'])] = {**ref, 'sha256': materials.digests[ref['path']]}
    refs = list(references.values())
    meta = {'inputs_sha256': fingerprint, 'material_references': refs,
            'consulted_materials': sorted({ref['path'] for ref in refs}), 'compilation_contexts': contexts}
    snapshot = material_snapshot({key: item for key, item in packet.items() if key not in {'specs', 'supplies', 'common_needs', 'compilation_contexts', 'history'}}, materials)
    return {**meta, 'value': value, 'telemetry': telemetry, 'material_packet': snapshot,
            'review_inputs': deepcopy(meta) if role == 'review' else {}}
