"""Component role protocol, merged drafts and fixed-material review."""
import json
import unittest

from stage2.exchange import ExchangeFailure
from stage2_component.roles import execute, review_report, write_report
from tests import test_stage2_roles as fixtures
from tests.test_stage2_roles import BODY, TERMS, BUILTIN


class ComponentRoleTests(unittest.TestCase):
    add_material = fixtures.RoleTests.add_material

    def setUp(self):
        fixtures.RoleTests.setUp(self)
        self.graph.groups = {'ab': ['a', 'b'], 'c': ['c']}
        self.graph.coverage_gaps = []
        self.records = {'ab': {}, 'c': {}}

    def run_role(self, task, model):
        return execute(task, self.graph, self.records, self.materials,
                       {ident: BUILTIN for ident in self.graph.nodes},
                       lambda role, cid: model, timeout=5)

    def draft(self, cid='ab', tag='initial'):
        members = self.graph.groups[cid]
        return {'component_id': cid, 'tag': tag, 'specs': {key: BODY for key in members},
                'supplies': [{'call_id': key, **TERMS} for member in members for key in self.graph.outgoing[member]]}

    def finish(self, value):
        return json.dumps({'tool': 'finish', 'report': value})

    def test_single_dispatch_covers_all_members_and_internal_calls(self):
        captured = []
        def model(messages, *, timeout):
            captured.append(json.loads(messages[1]['content']))
            return self.finish(self.draft())
        outcome = self.run_role({'component_id': 'ab', 'kind': 'write'}, model)
        self.assertEqual(len(captured), 1)
        self.assertEqual(set(captured[0]['members']), {'a', 'b'})
        self.assertEqual(set(captured[0]['required_call_ids']), {'ab', 'ab2', 'ba', 'bc'})
        self.assertEqual(set(outcome['value']['specs']), {'a', 'b'})
        self.assertEqual(len(captured[0]['compile_profiles']), 5)
        self.assertGreater(len(captured[0]['members']['a']['source']['text']), 150000)

    def test_scope_distinguishes_outside_callers_from_missing_in_scope_supply(self):
        # The same graph edge is background in a narrow run and an obligation
        # in a run that includes its caller, even before that caller has a draft.
        for selected, expected in [({'c': {}}, 'outside_run'),
                                   ({'ab': {}, 'c': {}}, 'in_scope')]:
            with self.subTest(expected=expected):
                self.records = selected
                def writer(messages, *, timeout):
                    packet = json.loads(messages[1]['content'])
                    edge = packet['members']['c']['incoming']['bc']
                    self.assertEqual(edge['analysis_scope'], expected)
                    self.assertIsNone(edge['supply_version'])
                    self.assertEqual(packet['verification_scope']['selected_function_ids'],
                                     ['c'] if expected == 'outside_run' else ['a', 'b', 'c'])
                    return self.finish(self.draft('c'))
                outcome = self.run_role({'component_id': 'c', 'kind': 'write'}, writer)
                self.records['c'] = {**outcome['value'],
                                     'material_packet': outcome['material_packet'],
                                     'material_references': outcome['material_references']}
                def reviewer(messages, *, timeout):
                    packet = json.loads(messages[1]['content'])
                    self.assertEqual(packet['members']['c']['incoming']['bc']['analysis_scope'], expected)
                    self.assertIn('verification_scope', packet)
                    return self.finish({'component_id': 'c', 'tag': 'initial', 'status': 'approved'})
                self.run_role({'component_id': 'c', 'kind': 'review'}, reviewer)

    def test_partial_revision_merges_specs_and_supply_by_call_id(self):
        record = self.draft()
        changed = {**BODY, 'post_condition': 'revised result'}
        task = {'component_id': 'ab', 'kind': 'write', 'tag': 'own_spec'}
        report = {'component_id': 'ab', 'tag': 'own_spec', 'specs': {'b': changed},
                  'supplies': [{'call_id': 'bc', **TERMS, 'needed': 'new guarantee'}]}
        value = write_report(report, task, record, ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])
        self.assertEqual(value['specs'], {'a': BODY, 'b': changed})
        self.assertEqual(len(value['supplies']), 4)
        self.assertEqual(next(row for row in value['supplies'] if row['call_id'] == 'bc')['needed'], 'new guarantee')
        with self.assertRaises(ValueError):
            write_report(report, task, {}, ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])

    def test_common_needs_survive_partial_revision_and_reach_reviewer(self):
        ref = {'path': 'project/target/b.c', 'start': 1, 'end': 1}
        def need(name):
            return {'kind': 'definition', 'use': 'shared', 'need': name, 'evidence': [ref]}
        record = {**self.draft(), 'common_needs': [need('A'), need('D')]}
        self.records['ab'] = record
        task = {'component_id': 'ab', 'tag': 'own_spec', 'kind': 'write'}
        def writer(messages, *, timeout):
            self.assertEqual(json.loads(messages[1]['content'])['common_needs'], record['common_needs'])
            return self.finish({'component_id': 'ab', 'tag': 'own_spec', 'common_needs': [
                {**need('updated A'), 'replace_index': 0}, need('M'), need('M')]})
        result = self.run_role(task, writer)
        expected = [need('updated A'), need('D'), need('M')]
        self.assertEqual(result['value']['common_needs'], expected)
        self.records['ab'] = {**result['value'], 'material_packet': result['material_packet'],
                              'material_references': result['material_references']}
        def reviewer(messages, *, timeout):
            self.assertEqual(json.loads(messages[1]['content'])['common_needs'], expected)
            return self.finish({'component_id': 'ab', 'tag': 'own_spec', 'status': 'approved'})
        self.run_role({**task, 'kind': 'review'}, reviewer)

    def test_wrong_tag_incomplete_draft_and_duplicate_calls_rejected(self):
        for bad in ({**self.draft(), 'tag': 'own_spec'},
                    {**self.draft(), 'specs': {'a': BODY}},
                    {**self.draft(), 'supplies': self.draft()['supplies'] * 2}):
            with self.subTest(bad=bad), self.assertRaises(ExchangeFailure):
                self.run_role({'component_id': 'ab', 'kind': 'write'}, lambda *args, **kwargs: self.finish(bad))

    def test_writer_supplemental_source_and_config_replayed_without_tools(self):
        header = 'project/target/helper.h'
        self.add_material(header, ['#define HELPER 1'])
        def writer(messages, *, timeout):
            if len(messages) == 2:
                return json.dumps({'tool': 'search', 'path': header, 'query': 'HELPER'})
            if len(messages) == 4:
                return json.dumps({'tool': 'get_compilation_context', 'function_id': 'a', 'path': 'project/target/unit-0.c'})
            return self.finish(self.draft())
        written = self.run_role({'component_id': 'ab', 'kind': 'write'}, writer)
        self.records['ab'] = {**written['value'], **{key: written[key] for key in ('material_packet', 'material_references', 'compilation_contexts')}}
        def reviewer(messages, *, timeout):
            packet = json.loads(messages[1]['content'])
            self.assertIn(header, {row['path'] for row in packet['source_materials']})
            self.assertEqual(packet['compilation_contexts'][0]['response']['arguments'][1], '-DMODE=0')
            self.assertNotIn('可用工具 read', messages[0]['content'])
            if len(messages) == 2:
                return json.dumps({'tool': 'get_compilation_context', 'function_id': 'a'})
            self.assertIn('no supplementary', messages[-1]['content'])
            return self.finish({'component_id': 'ab', 'tag': 'initial', 'status': 'approved'})
        outcome = self.run_role({'component_id': 'ab', 'kind': 'review'}, reviewer)
        self.assertEqual(outcome['value']['status'], 'approved')
        self.assertEqual(outcome['telemetry']['reads'], 0)
        self.assertEqual(written['material_references'], outcome['material_references'])

    def test_upstream_feedback_only_targets_actual_external_caller(self):
        task = {'component_id': 'c', 'tag': 'callee_question'}
        report = {'component_id': 'c', 'tag': 'callee_question', 'status': 'conditional', 'reason': 'Does B retain storage?',
                  'feedback': [{'kind': 'upstream', 'target_component_id': 'ab', 'call_ids': ['bc']}]}
        value = review_report(report, task, self.graph, ['c'])
        self.assertEqual(value['feedback'][0]['target_component_id'], 'ab')
        self.assertEqual(value['feedback'][0]['tag'], 'callee_question')
        report['feedback'][0]['call_ids'] = ['ab']
        with self.assertRaises(ValueError):
            review_report(report, task, self.graph, ['c'])

    def test_initial_missing_members_accepts_correction_only(self):
        def writer(messages, *, timeout):
            if len(messages) == 2:
                draft = self.draft()
                draft['specs'] = {'a': BODY, 'b': {'signature': 'invalid'}}
                return self.finish(draft)
            response = json.loads(messages[-1]['content'])
            self.assertEqual(response['accepted_members'], ['a'])
            self.assertEqual(response['pending_members'], ['b'])
            self.assertEqual(response['pending_call_ids'], [])
            return self.finish({'component_id': 'ab', 'tag': 'initial', 'specs': {'b': BODY}})
        value = self.run_role({'component_id': 'ab', 'kind': 'write'}, writer)['value']
        self.assertEqual(set(value['specs']), {'a', 'b'})
        self.assertEqual(len(value['supplies']), 4)

    def test_review_own_feedback_keeps_component_and_tag(self):
        task = {'component_id': 'ab', 'tag': 'upstream_change'}
        report = {**task, 'status': 'revise', 'reason': 'Failure returns NULL.',
                  'feedback': [{'kind': 'own_spec', 'target_component_id': 'ab', 'call_ids': []}]}
        value = review_report(report, task, self.graph, ['a', 'b'])
        self.assertEqual(value['feedback'][0]['source_component_id'], 'ab')
        self.assertEqual(value['feedback'][0]['tag'], 'upstream_change')


    def test_revision_can_confirm_no_change_but_not_close_issues(self):
        record = self.draft()
        record['issues'] = {'issue-1': {'status': 'open', 'reason': 'input coverage'}}
        task = {'component_id': 'ab', 'tag': 'upstream_change'}
        report = {**task, 'no_change_reason': 'Existing cases cover both current entries.',
                  'issue_answers': {'issue-1': 'The caller already establishes this relation.'},
                  'contract_proposals': [{'reason': 'Alternative scope only', 'proposed_change': 'n > 0',
                                          'affected_requirement': 'all n >= 0'}]}
        value = write_report(report, task, record, ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])
        self.assertEqual(value['specs'], record['specs'])
        self.assertEqual(record['issues']['issue-1']['status'], 'open')
        self.assertIn('contract_proposals', value)
        with self.assertRaises(ValueError):
            write_report({**report, 'issue_updates': []}, task, record, ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])
        with self.assertRaises(ValueError):
            write_report({**report, 'specs': {'a': BODY}}, task, record, ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])

    def test_review_must_account_for_every_open_issue(self):
        record = {'issues': {'old': {'status': 'open', 'call_ids': ['bc']}}}
        task = {'component_id': 'ab', 'tag': 'own_spec'}
        report = {**task, 'status': 'approved'}
        with self.assertRaises(ValueError):
            review_report(report, task, self.graph, ['a', 'b'], record)
        report['issue_updates'] = [{'issue_id': 'old', 'status': 'open', 'reason': 'Still missing.'}]
        with self.assertRaises(ValueError):
            review_report(report, task, self.graph, ['a', 'b'], record)
        report['issue_updates'] = [{'issue_id': 'old', 'status': 'resolved', 'reason': 'Current supply establishes it at bc.'}]
        value = review_report(report, task, self.graph, ['a', 'b'], record)
        self.assertEqual(value['issue_updates'][0]['status'], 'resolved')
        self.assertEqual(record['issues']['old']['status'], 'open')

    def test_new_issue_and_feedback_are_bound_to_actual_call(self):
        task = {'component_id': 'c', 'tag': 'initial'}
        issue = {'requirement': 'Preserve storage needed after bc', 'call_ids': ['bc'],
                 'kind': 'proof_gap', 'reason': 'Lifetime not supplied.'}
        report = {**task, 'status': 'conditional', 'reason': 'Lifetime not supplied.', 'issues': [issue],
                  'feedback': [{'kind': 'upstream', 'target_component_id': 'ab', 'call_ids': ['bc'], 'issue_index': 0}]}
        value = review_report(report, task, self.graph, ['c'])
        self.assertEqual(value['feedback'][0]['issue_index'], 0)
        with self.assertRaises(ValueError):
            review_report({**report, 'issues': [{**issue, 'call_ids': ['ab']}]}, task, self.graph, ['c'])
        report['feedback'][0]['issue_index'] = 2
        with self.assertRaises(ValueError):
            review_report(report, task, self.graph, ['c'])

    def test_history_reaches_reviewer_even_when_material_packet_is_reused(self):
        written = self.run_role({'component_id': 'ab', 'kind': 'write'},
                                lambda *a, **k: self.finish(self.draft()))
        self.records['ab'] = {**written['value'], 'material_packet': written['material_packet'],
                              'material_references': written['material_references'],
                              'issues': {'issue-1': {'status': 'open', 'reason': 'Check retained entry.'}}}
        def reviewer(messages, *, timeout):
            packet = json.loads(messages[1]['content'])
            self.assertIn('issue-1', packet['history']['open_issues'])
            if len(messages) == 2:
                return json.dumps({'tool': 'get_history', 'offset': 0, 'limit': 1})
            self.assertNotIn('error', json.loads(messages[-1]['content']))
            return self.finish({'component_id': 'ab', 'tag': 'own_spec', 'status': 'approved',
                'issue_updates': [{'issue_id': 'issue-1', 'status': 'resolved',
                                   'reason': 'Checked all current entries and the preserved condition.'}]})
        self.run_role({'component_id': 'ab', 'kind': 'review', 'tag': 'own_spec'}, reviewer)

    def test_new_protocol_cannot_omit_findings_or_call_a_gap_blocked(self):
        self.records['ab'] = self.draft()
        task = {'component_id': 'ab', 'kind': 'review', 'tag': 'initial', 'history_protocol': 1}
        report = {'component_id': 'ab', 'tag': 'initial', 'status': 'conditional', 'reason': 'Missing a fact.'}
        with self.assertRaises(ExchangeFailure):
            self.run_role(task, lambda *a, **k: self.finish(report))
        report['issues'] = [{'requirement': 'Result used after bc', 'call_ids': ['bc'],
                             'kind': 'proof_gap', 'reason': 'Missing a fact.'}]
        result = self.run_role(task, lambda *a, **k: self.finish(report))
        self.assertEqual(result['value']['status'], 'conditional')
        report['status'] = 'blocked'
        with self.assertRaises(ExchangeFailure):
            self.run_role(task, lambda *a, **k: self.finish(report))


    def test_answer_withdrawal_validates_active_ids_and_preserves_issue(self):
        record = self.draft()
        task = {'component_id': 'ab', 'tag': 'own_spec', 'active_answers': {'fb-1': 'prior proof'},
                'feedback': [{'feedback_id': 'fb-1'}]}
        report = {'component_id': 'ab', 'tag': 'own_spec',
                  'withdrawn_answers': {'fb-1': 'New source invalidates the prior proof.'}}
        result = write_report(report, task, record, ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])
        self.assertEqual(result['withdrawn_answers'], report['withdrawn_answers'])
        self.assertEqual(result['specs'], record['specs'])
        for bad in ({'unknown': 'reason'}, {'fb-1': ''}, ['fb-1']):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                write_report({**report, 'withdrawn_answers': bad}, task, record,
                             ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])
        with self.assertRaises(ValueError):
            write_report({**report, 'answers': {'fb-1': 'replacement'}}, task, record,
                         ['a', 'b'], {'ab', 'ab2', 'ba', 'bc'}, [])



if __name__ == '__main__':
    unittest.main()
