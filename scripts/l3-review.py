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
        expected_models = {str(p.relative_to(ROOT)): sha(p)
                           for p in sorted(model_path.glob('*.sml'))}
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
            if binding == 'draft-pending-inventory':
                draft_reviewed += 1
            all_recorded.add(goal)

    historical_unchanged = sum(1 for goal, digest in old.get('goals', {}).items()
                               if inventory.get('goals', {}).get(goal) == digest)
    for goal in old_goals & all_recorded:
        errors.append(goal + ': duplicate legacy and current attribution')
    if errors:
        raise ValueError('; '.join(errors))
    return {'records': len(records), 'inventory_reviewed': inventory_reviewed,
            'draft_reviewed': draft_reviewed,
            'historical_goals_unchanged': historical_unchanged,
            'unattributed_inventory_goals': len(set(inventory.get('goals', {})) - old_goals - all_recorded),
            'unattributed_status': 'UNKNOWN', 'proof_validity': 'NOT_EVALUATED'}


if __name__ == '__main__':
    try:
        print(json.dumps(check(), sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise SystemExit(str(exc))
