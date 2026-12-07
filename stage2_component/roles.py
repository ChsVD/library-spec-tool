"""Unified writing and fixed-material forward review of frozen components."""
from copy import deepcopy
from pathlib import Path

from stage2.exchange import PendingReport, request
from stage2.inputs import digest
from stage2.roles import TAGS, CONFIG, common_needs, feedback_ids, make_packet as function_packet, object_rows, source_ref, spec, text

GUIDE = Path(__file__).resolve().parents[1].joinpath('stage2', 'AGENTS.md').read_text(encoding='utf-8').split('正向审核统一交')[0]
DELEGATION = '主角色可按需委派助手；助手共享本次预算和材料权限，主角色负责唯一最终 JSON。审核助手也只能使用同一份固定材料，不得补读。'
WRITE = '''为一个强连通分量统一起草或修订中文自然语言规约，单成员也走同一入口。
从全部入口的不同用途出发，保留各入口适用条件，协调所有成员及组内调用；组内互引不能证明保障。
报告直接包含 component_id、原样 tag、specs（成员 ID 到 signature/pre_condition/post_condition 的映射）、supplies。
supplies 每项为 {call_id,condition,available,needed}，涵盖 required_call_ids（组内与出组调用）。
供写到达调用时提供的资源和条件；需写调用后实际使用的保证。内建操作使用按编译配置绑定的已发布规则，缺口说明其影响。
initial 交所有成员和全部供需。own_spec 按具体反例修正成员正文及受影响供需；callee_question 核对下层质疑并修订或答复；
upstream_change 对照旧入口与新入口要求或上层答复更新受影响条款及后续调用。
修订可只交 specs 中改变的成员以及 supplies 中改变的 call_id，省略部分沿用原稿。
对收到的反馈可交 answers:{feedback_id:处理结果与依据}；只回答已有证据支持的问题。
可选 common_needs:[{kind:definition|lemma|strategy,use,need,evidence:[{path,start,end}]}]。
修订时 common_needs 只交新增或更新条目。更新已有条目时加 replace_index，指向输入中该条目从 0 开始的位置；省略或交空列表会保留已有条目。
必要但待证的保障写明假设、来源及影响，不能用组内循环引用当证明。
'''
REVIEW = '''统一审核整个强连通分量，只交一个带 component_id 和原样 tag 的结论，不按成员独立交稿。
只用当前稿作者保存的同一份材料，不补读，不查询编译配置。
initial 核对全部入口用途、成员实现及组内一致性；own_spec 对照反例和改动核对受影响入口；
callee_question 检查原问题、答复和供需实际变化；upstream_change 检查新用法及受影响出组供需。
先假定列明前提成立再判断必要承诺；组内相互引用不能证明保障。
报告为 {component_id,tag,status,reason,feedback}。approved 表示必要条件均落实；
conditional 的 reason 指出待证条件及影响的入口，普通待定结束本轮；仅待直接下层兑现时 reason 以“仅待下层兑现：”开头。
revise 的 reason 指出可纠正的具体条款及反例；feedback:[{kind:own_spec,target_component_id:本组ID,call_ids:[]}]。
blocked 给出前提成立仍违反必要承诺的合法输入或路径、实际结果及违反的承诺。
上层供需可纠正的问题可用 feedback kind=upstream，target_component_id 指上层组，call_ids 限其进入本组的调用。
跨组质疑仅限外部可提供且会改变判断的新事实，使用同一个 feedback 数组中的 upstream 项，reason 写明所缺外部事实。
没有新事实的普通待定不发质疑。所有具体问题、条件及反例写 reason；不要交逐成员结果或辅助 issues 等字段。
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
    if set(report) - {'component_id', 'tag', 'specs', 'supplies', 'answers', 'common_needs', 'cannot_revise'}:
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
    previous = record.get('common_needs', [])
    needs = (common_needs(report, delivered) if task['tag'] == 'initial'
             else revised_needs(report, previous, delivered))
    if task['tag'] != 'initial' and not (patch or supplies or answers or needs != previous or report.get('cannot_revise')):
        raise ValueError('revision must contain a patch or an answer')
    result = {'specs': merged_specs, 'supplies': sorted(complete, key=lambda row: row['call_id']),
              'common_needs': needs}
    if answers:
        result['answers'] = answers
    if 'cannot_revise' in report:
        result['cannot_revise'] = text(report, 'cannot_revise')
    return result


def review_report(report, task, graph, members):
    if set(report) - {'component_id', 'tag', 'status', 'reason', 'feedback'}:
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
        if not isinstance(row, dict) or row.keys() != {'kind', 'target_component_id', 'call_ids'}:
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
    return {'status': status, 'reason': reason, 'feedback': normalized}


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
    owners = {ident: cid for cid, row in records.items() for ident in row.get("members", [])}
    for ident in members:
        local, excerpts, _, _ = function_packet(
            {**{k: task[k] for k in ('incoming_supplies', 'incoming_versions') if k in task}, 'function_id': ident, 'kind': 'write', 'tag': 'initial'}, graph, functions, materials, builtins_by_ident[ident])
        local.pop('task')
        for call_id, site in local['incoming'].items():
            site['caller_component_id'] = owners.get(site['caller'])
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
            for key in set(report) - {'component_id', 'tag', 'specs', 'supplies', 'common_needs'}:
                errors.append(f'unexpected field: {key}')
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
            complete = {**report, 'specs': initial_parts['specs'], 'supplies': list(initial_parts['supplies'].values()),
                        'common_needs': initial_parts.get('common_needs', [])}
            body = write_report(complete, task, record, members, packet['required_call_ids'], delivered)
        else:
            body = (review_report(report, task, graph, members) if role == 'review' else
                    write_report(report, task, record, members, packet['required_call_ids'], delivered))
        return {'component_id': cid, 'tag': task['tag'], **body}
    prompt = (WRITE + CONFIG if role == 'write' else REVIEW) + '\n' + GUIDE + '\n' + DELEGATION
    fingerprint = digest({'packet': packet, 'prompt': prompt})
    value, telemetry = request(factory(role, cid), prompt, packet, materials, validate, timeout=timeout,
                               initial_reads=reads, allowed_paths=materials.paths, on_action=on_action,
                               tools={'get_compilation_context': config} if role == 'write' else {},
                               allow_material_tools=role == 'write', max_rounds=max(12, len(members) * 4 + 3))
    references = {}
    for row in last_delivered:
        ref = source_ref(row)
        references[(ref['path'], ref['start'], ref['end'])] = {**ref, 'sha256': materials.digests[ref['path']]}
    refs = list(references.values())
    meta = {'inputs_sha256': fingerprint, 'material_references': refs,
            'consulted_materials': sorted({ref['path'] for ref in refs}), 'compilation_contexts': contexts}
    snapshot = material_snapshot({key: item for key, item in packet.items() if key not in {'specs', 'supplies', 'common_needs', 'compilation_contexts'}}, materials)
    return {**meta, 'value': value, 'telemetry': telemetry, 'material_packet': snapshot,
            'review_inputs': deepcopy(meta) if role == 'review' else {}}
