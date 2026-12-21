"""Read-only regression test for the migration/l3-021 reviewed model gate."""
import ast
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / 'scripts/check-installed.py'


def inventory():
    # Read the literal theory inventory used by check-installed.py; this keeps the
    # test's accepted Header/Contracts/Projection list tied to the production gate.
    tree = ast.parse(CHECKER.read_text())
    candidates = [node.value for node in ast.walk(tree)
                  if isinstance(node, ast.Assign)
                  and any(isinstance(target, ast.Name) and target.id == 'theories'
                          for target in node.targets)]
    if len(candidates) != 1:
        raise AssertionError('could not identify unique check-installed theories list')
    return ast.literal_eval(candidates[0])


def expected_review_models(theories):
    expected = {'migration/l3-sources.json'}
    for _, folder, names, _ in theories:
        for name in names:
            expected.add(f'hol4/l3/{folder}{name}.sml')
    expected.update('hol4/installed/' + name + '.sml'
                    for name in ('Bytes', 'Image', 'Contracts', 'Jump'))
    return expected


def validate_allocator(doc):
    def pinned(path):
        data = (ROOT / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != doc['inputs'].get(path):
            raise ValueError('allocator input drift ' + path)
        return data

    packets = json.loads(pinned('migration/allocator-candidates.json'))
    for task, theory, namespace in (
            ('vm-root-allocator-guard', 'AllocatorGuard', 'AllocatorGuard021'),
            ('vm-root-malloc-prefix', 'MallocPrefix', 'AllocatorMallocPrefix021'),
            ('vm-root-growth-guard', 'RootGrowthGuard', 'RootGrowthGuard021')):
        packet = packets[task]
        for path, digest in packet['inputs'].items():
            if hashlib.sha256(pinned(path)).hexdigest() != digest:
                raise ValueError('allocator packet drift ' + path)
        draft = 'migration/l3-drafts/' + task + '/'
        for name in ('Header.sml', 'Contracts.sml'):
            if pinned(draft + name) != pinned('hol4/l3/' + theory.lower() + '/' + name):
                raise ValueError('allocator model drift ' + task)
        prefix = 'L3' + theory + '021.'
        labels = []
        for row in pinned(draft + 'reviewed.tsv').splitlines():
            key, body = row.split(b'\t', 1)
            ns, label = key.decode().split('.', 1)
            if ns != namespace or doc['goals'].get(prefix + label) != hashlib.sha256(body).hexdigest():
                raise ValueError('allocator conclusion drift ' + label)
            labels.append(label)
        registered = sorted(k[len(prefix):] for k in doc['goals'] if k.startswith(prefix))
        if packet['pending'] or sorted(packet['expected']) != registered or sorted(labels) != registered:
            raise ValueError('allocator coverage drift ' + task)


def validate(doc):
    inputs = doc['inputs']
    review = doc['review']
    theories = inventory()
    labels = [theory + '.' + label for theory, _, _, goals in theories for label in goals]
    if sorted(labels) != sorted(doc['goals']):
        raise ValueError('theory inventory drift')
    validate_allocator(doc)
    expected = expected_review_models(theories)
    if set(review['models']) != expected:
        raise ValueError('review model set drift')
    for path in expected:
        digest = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        if review['models'][path] != digest or inputs.get(path, digest) != digest:
            raise ValueError('reviewed model digest drift ' + path)
    if review['reviewers'] != ['kt2', 'qe61a']:
        raise ValueError('legacy reviewer scope drift')
    if review['verdict'] != 'approved_local_model' or review['goals'] != doc['goals']:
        raise ValueError('legacy review binding drift')


def check_current_manifest():
    doc = json.loads((ROOT / 'migration/l3-021.json').read_text())
    validate(doc)
    return len(doc['review']['models'])


def test_proof_sml_inclusion_rejected():
    doc = json.loads((ROOT / 'migration/l3-021.json').read_text())
    path = 'hol4/l3/vmrootimageall/Proof.sml'
    doc['review']['models'][path] = doc['inputs'][path]
    try:
        validate(doc)
    except ValueError as exc:
        assert 'review model set drift' in str(exc)
    else:
        raise AssertionError('Proof.sml inclusion was accepted')


def test_legacy_reviewer_mutation_rejected():
    doc = json.loads((ROOT / 'migration/l3-021.json').read_text())
    changed = copy.deepcopy(doc)
    changed['review']['reviewers'][0] = 'silently-substituted-reviewer'
    try:
        validate(changed)
    except ValueError as exc:
        assert 'legacy reviewer scope drift' in str(exc)
    else:
        raise AssertionError('legacy reviewer mutation was accepted')


def test_allocator_mutations_rejected():
    doc = json.loads((ROOT / 'migration/l3-021.json').read_text())
    label = 'L3MallocPrefix021.allocator_malloc_size_comparison_step'
    for reason in ('theory inventory drift', 'allocator conclusion drift', 'allocator input drift'):
        changed = copy.deepcopy(doc)
        if reason == 'theory inventory drift':
            del changed['goals'][label]
        elif reason == 'allocator conclusion drift':
            changed['goals'][label] = '0' * 64
        else:
            del changed['inputs']['hol4/allocator/StoreOrder.sml']
        changed['review']['goals'] = changed['goals'].copy()
        try:
            validate(changed)
        except ValueError as exc:
            assert reason in str(exc)
        else:
            raise AssertionError('accepted ' + reason)


if __name__ == '__main__':
    count = check_current_manifest()
    test_proof_sml_inclusion_rejected()
    test_legacy_reviewer_mutation_rejected()
    test_allocator_mutations_rejected()
    print(f'BURI_L3_INSTALLED_REVIEW_PREFLIGHT_OK models={count} mutation_checks=5')
