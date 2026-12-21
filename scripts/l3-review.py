#!/usr/bin/env python3
"""Check advisory reviewer attribution and exact local source bindings (not proof validity)."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / 'migration/l3-021.json'
MANIFEST = ROOT / 'migration/l3-review.json'

LEGACY_REVIEW_SHA256 = '801d20ee54f9a9e20bfa3a9d040e32c753063c6cd3b488005fa43ddd3a1ba88f'
FAST_DRAFT_GOAL_SHA256 = {
    'L3VMRootFast021.vm_root_fast_branch': '24b1e5125087ea347e0ba6268130a5ff8a2efab37b4df94b5ed58a74d0342b06',
    'L3VMRootFast021.vm_root_fast_24': '492708d7bd94ce9002a85678d7f67e2b7b566f28f04c0d560abf6e0f4a1002d7',
    'L3VMRootFast021.vm_root_fast_full_witness': '981f3b576445e7b17c011c2e7fb937885a3e2a1030adab19c0d0119d8d991fac',
}

EXPECTED = {
    'L3VMRootFast021': ('kt1', 'pre-replay-review', 'draft-pending-inventory',
                        'migration/l3-drafts/vm-root-fast',
                        {'L3VMRootFast021.vm_root_fast_branch',
                         'L3VMRootFast021.vm_root_fast_24',
                         'L3VMRootFast021.vm_root_fast_full_witness'}),
    'L3VmRootResources021': ('qe61d', 'theory-review', 'l3-021-inventory',
                              'hol4/l3/vmrootresources', {
        'L3VmRootResources021.vm_root_resource_iterations',
        'L3VmRootResources021.vm_root_resource_finite_safe',
        'L3VmRootResources021.vm_root_resource_iteration_bound',
        'L3VmRootResources021.vm_root_resource_equal_capacity',
        'L3VmRootResources021.vm_root_resource_zero_target',
        'L3VmRootResources021.vm_root_resource_zero_capacity_positive_target',
        'L3VmRootResources021.vm_root_resource_overflow_boundary',
        'L3VmRootResources021.vm_root_resource_final_double_wrap_boundary',
        'L3VmRootResources021.vm_root_resource_init',
        'L3VmRootResources021.vm_root_resource_init_zero_witness',
        'L3VmRootResources021.vm_root_resource_safe_loop_witness',
        'L3VmRootResources021.vm_root_resource_fallback_safe_execution',
        'L3VmRootResources021.vm_root_resource_final_double_wrap_execution'}),
    'L3VmRootResourceDiscipline021': ('image_advice63', 'pre-proof-review', 'l3-021-inventory',
                                      'hol4/l3/vmrootresourcediscipline', {
        'L3VmRootResourceDiscipline021.vm_root_resource_fast_push_preserves_bounds',
        'L3VmRootResourceDiscipline021.vm_root_resource_zero_fallback_preserves_bounds',
        'L3VmRootResourceDiscipline021.vm_root_resource_doubling_push_preserves_bounds',
        'L3VmRootResourceDiscipline021.vm_root_resource_allocator_limit_rejects_2_to_59',
        'L3VmRootResourceDiscipline021.vm_root_resource_bounded_pop_preserves_bounds',
        'L3VmRootResourceDiscipline021.vm_root_resource_bounded_multi_pop_preserves_bounds',
        'L3VmRootResourceDiscipline021.vm_root_resource_callback_restore_preserves_bounds',
        'L3VmRootResourceDiscipline021.vm_root_resource_doubling_boundary_and_next_request_wrap'}),
    'L3VmRootZeroInit021': ('image_advice63', 'pre-proof-review', 'l3-021-inventory',
                            'hol4/l3/vmrootzeroinit', {
        'L3VmRootZeroInit021.vm_root_init_zero_bytes_imply_three_fields',
        'L3VmRootZeroInit021.vm_root_init_zero_prefix_implies_three_fields',
        'L3VmRootZeroInit021.vm_root_init_zero_bytes_satisfiable',
        'L3VmRootZeroInit021.vm_root_init_nonwrap_satisfiable',
        'L3VmRootZeroInit021.vm_root_init_zero_prefix_satisfiable',
        'L3VmRootZeroInit021.vm_root_init_offsets_nonwrapping'}),
    'L3VmRootRequestBridge021': ('image_advice63', 'pre-proof-review', 'l3-021-inventory',
                                  'hol4/l3/vmrootrequestbridge', {
        'L3VmRootRequestBridge021.vm_root_request_positive_capacity_exact',
        'L3VmRootRequestBridge021.vm_root_request_guard_and_capacity_bridge',
        'L3VmRootRequestBridge021.vm_root_request_positive_full_push_preserves_invariant',
        'L3VmRootRequestBridge021.vm_root_request_guard_implies_allocator_arithmetic_bound',
        'L3VmRootRequestBridge021.vm_root_request_restore_invariant',
        'L3VmRootRequestBridge021.vm_root_request_zero_fallback',
        'L3VmRootRequestBridge021.vm_root_request_guard_alone_allows_wrap_witness'}),
    'L3VmRootReallocSuccess021': ('image_advice63', 'pre-proof-review', 'l3-021-inventory',
                                  'hol4/l3/vmrootreallocsuccess', {
        'L3VmRootReallocSuccess021.vm_root_realloc_success_composed',
        'L3VmRootReallocSuccess021.vm_root_realloc_success_joint_witness'}),
    'L3ReallocFailureDraft': ('strategy63', 'pre-proof-review', 'l3-021-inventory',
                                  'hol4/l3/vmrootreallocfailure', {
        'L3ReallocFailureDraft.vm_root_null_to_fprintf_entry',
        'L3ReallocFailureDraft.vm_root_null_fprintf_joint_witness'}),
    'L3AllocatorEntryDraft': ('strategy63', 'pre-proof-review', 'l3-021-inventory',
                              'hol4/l3/vmrootallocatorentry', {
        'L3AllocatorEntryDraft.allocator_realloc_entry_projection',
        'L3AllocatorEntryDraft.allocator_realloc_code_projection',
        'L3AllocatorEntryDraft.allocator_realloc_two_step_forwarding',
        'L3AllocatorEntryDraft.allocator_realloc_entry_nonhalted_witness'}),
    'L3VmRootGrowthArgs021': ('image_advice63', 'pre-proof-review', 'l3-021-inventory',
                              'hol4/l3/vmrootgrowthargs', {
        'L3VmRootGrowthArgs021.vm_root_growth_args_full_count_capacity',
        'L3VmRootGrowthArgs021.vm_root_growth_args_zero_fallback',
        'L3VmRootGrowthArgs021.vm_root_growth_args_safe_input',
        'L3VmRootGrowthArgs021.vm_root_growth_args_fallback_witness',
        'L3VmRootGrowthArgs021.vm_root_growth_args_positive_witness'}),
    'L3VmRootImageAll021': ('qe61b', 'theory-review', 'l3-021-inventory',
                             'hol4/l3/vmrootimageall', {
        'L3VmRootImageAll021.vm_root_image_shape_all',
        'L3VmRootImageAll021.vm_root_install_implies_all',
        'L3VmRootImageAll021.vm_root_image_witness_all',
        'L3VmRootImageAll021.vm_root_joint_satisfiability'}),
    'L3OverflowRoot021': ('kt1', 'post-proof-audit', 'l3-021-inventory',
                           'hol4/l3/overflowroot', {
        'L3OverflowRoot021.overflow_root_entry',
        'L3OverflowRoot021.overflow_root_entry_witness'}),
    'L3AllocatorGuard021': ('image_advice63', 'pre-proof-review', 'l3-021-inventory',
                            'hol4/l3/allocatorguard', {
        'L3AllocatorGuard021.allocator_nonnull_prefix_to_size_guard',
        'L3AllocatorGuard021.allocator_size_guard_two_way',
        'L3AllocatorGuard021.allocator_null_delegation',
        'L3AllocatorGuard021.allocator_guard_entry_witness',
        'L3AllocatorGuard021.allocator_nonnull_prefix_reachability_witness',
        'L3AllocatorGuard021.allocator_null_branch_witness',
        'L3AllocatorGuard021.allocator_size_guard_taken_witness',
        'L3AllocatorGuard021.allocator_size_guard_fallthrough_witness'}),
    'L3MallocPrefix021': ('strategy63', 'pre-proof-review', 'l3-021-inventory',
                          'hol4/l3/mallocprefix', {
        'L3MallocPrefix021.allocator_malloc_prefix_to_size_compare',
        'L3MallocPrefix021.allocator_malloc_size_comparison_step',
        'L3MallocPrefix021.allocator_malloc_size_guard_512_witness',
        'L3MallocPrefix021.allocator_malloc_size_guard_equality_witness'}),
    'L3RootGrowthGuard021': ('strategy63', 'pre-proof-review', 'l3-021-inventory',
                             'hol4/l3/rootgrowthguard', {
        'L3RootGrowthGuard021.root_growth_nonnull_guard',
        'L3RootGrowthGuard021.root_growth_zero_to_malloc',
        'L3RootGrowthGuard021.root_growth_full_witnesses',
        'L3RootGrowthGuard021.root_growth_zero_witness'}),
}


BATCHES = {
    'strategy63-post-proof-82': {
        'reviewer': 'strategy63', 'review_stage': 'post-proof-semantic-review',
        'source_baseline': '661a5e82a355b17d797cc20d24e27000f7b43040',
        'source_inventory_sha256': 'cd2998a58c4467300bdb754eb82a1ee359d65fb51c79c9fa49cc7bcdfea686f7',
        'goal_count': 82,
        'goal_set_sha256': 'bf9377909d2d60a5c2a3ea5c93db5ce59166692b19f010852eb08a38a3674894',
        'model_file_count': 398,
        'model_closure_sha256': 'c770890192f9049bb7a4c51ec20cd28e858e82d8aa31e88572694262378ca609',
        'theories': ('L3VMRootFrame021','L3VMRootFields021','L3RunVmRootCapacity021','L3VmRootNullDraft',
                     'L3VmRootPublish021','L3VMRootReturn021','L3VMRootPrefix021','L3VmRootImage021',
                     'L3VmRootGrowth021','LunaVMRootRealloc021','LunaVMRootResume021','L3VmRootFatalDraft',
                     'L3RunOverflowExit021','L3RunExitSetup021','L3RunExitCall021','L3RunRaiseEntry021',
                     'L3RaiseProtected021','L3RaiseInstallPacket021','L3RaiseFrame021','L3RaiseQuiet021',
                     'L3RaiseRoot021','L3RaiseEmptyCall021'),
        'exclude_caller_bounds': True,
    },
    'strategy63-post-proof-43': {
        'reviewer': 'strategy63', 'review_stage': 'post-proof-semantic-review',
        'source_baseline': '661a5e82a355b17d797cc20d24e27000f7b43040',
        'source_inventory_sha256': 'cd2998a58c4467300bdb754eb82a1ee359d65fb51c79c9fa49cc7bcdfea686f7',
        'goal_count': 43,
        'goal_set_sha256': 'd9b0d820dc1051f6e6e0e2a0bfd77cdd4e2f9548e46ab37b339917587c31a959',
        'model_file_count': 398,
        'model_closure_sha256': 'c770890192f9049bb7a4c51ec20cd28e858e82d8aa31e88572694262378ca609',
        'theories': ('L3RunStack021','L3RunLive021','L3RunSelector021','L3RunTable021','L3RunTransfer021',
                     'L3RunDispatch021','L3RunTags021','L3RunOpClass021','L3RunIntegerBranch021',
                     'L3RunIntegerEntry021','L3RunUntag021','L3RunOpRoute021','L3RunOpCalc021',
                     'L3RunRange021','L3RunValue021'),
        'exclude_caller_bounds': True,
    },
    'strategy63-post-proof-98': {
        'reviewer': 'strategy63', 'review_stage': 'post-proof-semantic-review',
        'source_baseline': '661a5e82a355b17d797cc20d24e27000f7b43040',
        'source_inventory_sha256': 'cd2998a58c4467300bdb754eb82a1ee359d65fb51c79c9fa49cc7bcdfea686f7',
        'goal_count': 98,
        'goal_set_sha256': '09d8f93a213d05987b2a8ef6f0102d9bc836e068e230e4cd7b43a8b086ea5abc',
        'model_file_count': 398,
        'model_closure_sha256': 'c770890192f9049bb7a4c51ec20cd28e858e82d8aa31e88572694262378ca609',
        'theories': ('L3Arity021','L3Body021','L3Bridge021','L3Call021','L3CallStack021','L3Enter021',
                     'L3Epilogue021','L3Exit021','L3Finish021','L3JalNext021','L3Operands021','L3Overflow021',
                     'L3Path021','L3Prologue021','L3Publish021','L3Rejoin021','L3Reload021','L3Resume021',
                     'L3Retag021','L3Selector021','L3Stack021','L3Store021','L3Stub021','L3Transfer021'),
        'exclude_caller_bounds': True,
    },
    'strategy63-caller-bounds-pre-proof': {
        'reviewer': 'strategy63', 'review_stage': 'pre-proof-review',
        'review_reference': '46090680', 'goal_count': 10,
        'goal_set_sha256': '19664ed7cbd1c87d5641503c00298a4af23fb5b213b5214c8a78bb91447b377d',
        'model_file_count': 401,
        'model_closure_sha256': '33ebc2f96ef1b7e5560b5591586af41065bb6999ea1ba42185f45f6d0c37f548',
        'theories': ('L3VmRootCallerBounds021',), 'exclude_caller_bounds': False,
    },
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text())


def check(manifest_path=MANIFEST, inventory_path=INVENTORY):
    doc, inventory = load(manifest_path), load(inventory_path)
    errors = []
    if doc.get('schema') != 'buri-l3-review-provenance-v1':
        errors.append('schema mismatch')
    if doc.get('meaning') != 'review attribution and byte bindings only; not proof validity':
        errors.append('meaning mismatch')
    legacy = doc.get('legacy', {})
    old = legacy.get('review', {})
    old_goals = {'L3Decode021.decode_blocks', 'L3Jal021.jal_execution'}
    if (legacy.get('source_revision') != 'aab92be'
            or legacy.get('source_path') != 'migration/l3-021.json'
            or set(old.get('goals', {})) != old_goals
            or len(old.get('models', {})) != 10
            or set(old.get('reviewers', [])) != {'kt2', 'qe61a'}
            or hashlib.sha256(json.dumps(old, sort_keys=True, separators=(',', ':')).encode()).hexdigest() != LEGACY_REVIEW_SHA256
            or legacy.get('canonical_review_sha256') != LEGACY_REVIEW_SHA256):
        errors.append('legacy attribution scope drift')
    if doc.get('unspecified_attribution') != 'UNKNOWN':
        errors.append('unspecified attribution must remain UNKNOWN')

    records = doc.get('records', [])
    by_theory = {r.get('theory'): r for r in records}
    if len(by_theory) != len(records) or set(by_theory) != set(EXPECTED):
        errors.append('review record omission, duplication, or addition')
    all_recorded = set()
    inventory_reviewed = 0
    record_pre_proof_reviewed = 0
    draft_reviewed = 0
    for theory, (reviewer, stage, binding, model_dir, expected_goals) in EXPECTED.items():
        r = by_theory.get(theory)
        if not r:
            continue
        if (r.get('reviewer'), r.get('review_stage'), r.get('binding_scope')) != (reviewer, stage, binding):
            errors.append(theory + ': reviewer or stage drift')
        goals = {g.get('id'): g for g in r.get('goals', [])}
        if len(goals) != len(r.get('goals', [])) or set(goals) != expected_goals:
            errors.append(theory + ': goal omission, duplication, or addition')
        model_path = ROOT / model_dir
        model_files = sorted(model_path.glob('*.sml'))
        if theory in ('L3VmRootResourceDiscipline021','L3VmRootGrowthArgs021','L3VmRootZeroInit021','L3VmRootReallocSuccess021','L3ReallocFailureDraft','L3VmRootRequestBridge021'):
            model_files = [p for p in model_files if p.name in ('Header.sml', 'Contracts.sml')]
        elif theory == 'L3AllocatorEntryDraft':
            model_files = [p for p in model_files if p.name in ('Header.sml','Projection.sml','Contracts.sml')]
        expected_models = {str(p.relative_to(ROOT)): sha(p) for p in model_files}
        if not expected_models or r.get('model_sha256') != expected_models:
            errors.append(theory + ': model closure omission or drift')
        for goal, g in goals.items():
            term = g.get('typed_term_sha256')
            conclusion = g.get('conclusion_sha256')
            if not isinstance(term, str) or len(term) != 64 or term != conclusion:
                errors.append(goal + ': typed term and conclusion binding mismatch')
            if theory == 'L3VMRootFast021' and conclusion != FAST_DRAFT_GOAL_SHA256.get(goal):
                errors.append(goal + ': fast draft conclusion digest drift')
            current = inventory.get('goals', {}).get(goal)
            if binding == 'l3-021-inventory':
                if current != conclusion:
                    errors.append(goal + ': conclusion inventory drift')
                else:
                    inventory_reviewed += 1
            elif current is not None:
                errors.append(goal + ': draft goal unexpectedly entered inventory')
            if (stage == 'pre-proof-review' and binding == 'l3-021-inventory'
                    and current == conclusion):
                record_pre_proof_reviewed += 1
            if binding == 'draft-pending-inventory':
                draft_reviewed += 1
            all_recorded.add(goal)

    batches = doc.get('batches', [])
    batch_by_id = {b.get('id'): b for b in batches}
    if len(batch_by_id) != len(batches) or set(batch_by_id) != set(BATCHES):
        errors.append('batch omission, duplication, or addition')
    post_proof_reviewed = 0
    pre_proof_reviewed = record_pre_proof_reviewed
    closure_cache = {}
    for batch_id, expected in BATCHES.items():
        batch = batch_by_id.get(batch_id)
        if not batch:
            continue
        expected_fields = ('reviewer', 'review_stage', 'goal_count', 'goal_set_sha256')
        for field in expected_fields:
            if batch.get(field) != expected[field]:
                errors.append(batch_id + ': ' + field + ' drift')
        if expected.get('source_baseline') and (batch.get('source_baseline') != expected['source_baseline']
                or batch.get('source_inventory_sha256') != expected['source_inventory_sha256']):
            errors.append(batch_id + ': source inventory binding drift')
        if expected.get('review_reference') and batch.get('review_reference') != expected['review_reference']:
            errors.append(batch_id + ': review reference drift')
        if tuple(batch.get('theories', ())) != expected['theories']:
            errors.append(batch_id + ': theory set drift')
        selected = {key: digest for key, digest in inventory.get('goals', {}).items()
                    if key.split('.', 1)[0] in expected['theories']}
        selected_digest = hashlib.sha256(json.dumps(selected, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        if len(selected) != expected['goal_count'] or selected_digest != expected['goal_set_sha256']:
            errors.append(batch_id + ': goal set omission or digest drift')
        overlap = set(selected) & all_recorded
        if overlap:
            errors.append(batch_id + ': duplicate goal attribution')
        all_recorded.update(selected)
        closure = batch.get('model_closure', {})
        scope = ('all SML entries in l3-021 inputs at baseline; excludes later caller-bounds, resource-discipline, growth-args, zero-init, realloc-success, realloc-failure, allocator-entry, request-bridge, allocator-guard, malloc-prefix, and root-growth-guard modules'
                 if expected['exclude_caller_bounds'] else
                 'all SML entries in current l3-021 input closure including caller-bounds; excludes later resource-discipline, growth-args, zero-init, realloc-success, realloc-failure, allocator-entry, request-bridge, allocator-guard, malloc-prefix, and root-growth-guard modules')
        if closure.get('scope') != scope or closure.get('closure') != {
                'file_count': expected['model_file_count'], 'sha256': expected['model_closure_sha256']}:
            errors.append(batch_id + ': model closure binding drift')
        closure_key = expected['exclude_caller_bounds']
        if closure_key not in closure_cache:
            model_inputs = {path: digest for path, digest in inventory.get('inputs', {}).items()
                            if path.endswith('.sml')
                            and 'hol4/l3/vmrootresourcediscipline/' not in path
                            and 'hol4/l3/vmrootgrowthargs/' not in path
                            and 'hol4/l3/vmrootzeroinit/' not in path
                            and 'hol4/l3/vmrootreallocsuccess/' not in path
                            and 'hol4/l3/vmrootreallocfailure/' not in path
                            and 'hol4/l3/vmrootallocatorentry/' not in path
                            and 'hol4/l3/vmrootrequestbridge/' not in path
                            and 'hol4/l3/allocatorguard/' not in path
                            and 'hol4/l3/mallocprefix/' not in path
                            and 'hol4/l3/rootgrowthguard/' not in path
                            and 'hol4/allocator/' not in path
                            and 'migration/l3-drafts/vm-root-allocator-guard/' not in path
                            and 'migration/l3-drafts/vm-root-malloc-prefix/' not in path
                            and 'migration/l3-drafts/vm-root-growth-guard/' not in path
                            and (not closure_key or 'hol4/l3/vmrootcallerbounds/' not in path)}
            model_digest = hashlib.sha256(json.dumps(model_inputs, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
            closure_ok = (len(model_inputs) == expected['model_file_count']
                          and model_digest == expected['model_closure_sha256'])
            drifted = [path for path, digest in model_inputs.items()
                       if not (ROOT / path).is_file() or sha(ROOT / path) != digest]
            closure_cache[closure_key] = (closure_ok, drifted)
        closure_ok, drifted = closure_cache[closure_key]
        if not closure_ok:
            errors.append(batch_id + ': model closure omission or digest drift')
        for path in drifted:
            errors.append(batch_id + ': imported model input drift ' + path)
        if expected['review_stage'] == 'post-proof-semantic-review':
            post_proof_reviewed += len(selected)
        else:
            pre_proof_reviewed += len(selected)

    historical_unchanged_ids = {goal for goal, digest in old.get('goals', {}).items()
                                if inventory.get('goals', {}).get(goal) == digest}
    historical_unchanged = len(historical_unchanged_ids)
    for goal in old_goals & all_recorded:
        errors.append(goal + ': duplicate legacy and current attribution')
    if errors:
        raise ValueError('; '.join(errors))
    batch_inventory_reviewed = post_proof_reviewed + (pre_proof_reviewed - record_pre_proof_reviewed)
    return {'records': len(records), 'batches': len(batches),
            'explicit_record_inventory_reviewed': inventory_reviewed,
            'batch_inventory_reviewed': batch_inventory_reviewed,
            'inventory_reviewed': inventory_reviewed + batch_inventory_reviewed,
            'post_proof_semantic_reviewed': post_proof_reviewed,
            'pre_proof_reviewed': pre_proof_reviewed,
            'draft_reviewed': draft_reviewed,
            'historical_goals_unchanged': historical_unchanged,
            'historical_goals_mismatched': len(old_goals) - historical_unchanged,
            'unattributed_inventory_goals': len(set(inventory.get('goals', {})) - historical_unchanged_ids - all_recorded),
            'unattributed_status': 'UNKNOWN', 'proof_validity': 'NOT_EVALUATED'}


if __name__ == '__main__':
    try:
        print(json.dumps(check(), sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise SystemExit(str(exc))
