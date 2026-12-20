"""Read-only regression test for the migration/l3-021 reviewed model gate."""
import ast
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / 'scripts/check-installed.py'


def expected_review_models():
    # Read the literal theory inventory used by check-installed.py; this keeps the
    # test's accepted Header/Contracts/Projection list tied to the production gate.
    tree = ast.parse(CHECKER.read_text())
    candidates = [node.value for node in ast.walk(tree)
                  if isinstance(node, ast.Assign)
                  and any(isinstance(target, ast.Name) and target.id == 'theories'
                          for target in node.targets)]
    if len(candidates) != 1:
        raise AssertionError('could not identify unique check-installed theories list')
    theories = ast.literal_eval(candidates[0])
    expected = {'migration/l3-sources.json'}
    for _, folder, names, _ in theories:
        for name in names:
            expected.add(f'hol4/l3/{folder}{name}.sml')
    expected.update('hol4/installed/' + name + '.sml'
                    for name in ('Bytes', 'Image', 'Contracts', 'Jump'))
    return expected


def validate(doc):
    inputs = doc['inputs']
    review = doc['review']
    expected = expected_review_models()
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


if __name__ == '__main__':
    count = check_current_manifest()
    test_proof_sml_inclusion_rejected()
    test_legacy_reviewer_mutation_rejected()
    print(f'BURI_L3_INSTALLED_REVIEW_PREFLIGHT_OK models={count} mutation_checks=2')
