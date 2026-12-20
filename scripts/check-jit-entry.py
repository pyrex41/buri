"""Replay source-bound HOL4 production model theorems and ground controls."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('repository')
cli.add_argument('--record', action='store_true', help='replace the replay snapshot after success')
args = cli.parse_args()
snapshot = root/'migration/production-replay.json'


def fingerprints():
    files = [*sorted((root/'hol4/production').glob('*.sml'))]
    files.extend(root/name for name in (
        'scripts/check-jit-entry.py', 'scripts/production-wave.py', 'scripts/hol4',
        'migration/production-wave.json', 'migration/entry-v021.json',
        'migration/entry-v021-reviews.json', 'migration/inline-model-review.json',
        'hol4/toolchain.lock.json', 'migration/jit-bytecode.sha256',
        'hol4/buriJitSweep021Script.sml', 'migration/rv64-entry.json',
        'ports/shen-jit/v021.lock.json'))
    return {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


inputs = fingerprints()
record = json.loads((root/'migration/entry-v021.json').read_text())
lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_text())
if record['revision'] != lock['commit'] or lock['release'] != 'v0.21':
    sys.exit('v0.21 pin mismatch')
for name, digest in record['sources'].items():
    data = subprocess.check_output(['git', '-C', args.repository, 'cat-file', 'blob',
                                    lock['commit'] + ':' + name], timeout=20)
    if hashlib.sha256(data).hexdigest() != digest:
        sys.exit('release source mismatch ' + name)
with tempfile.TemporaryDirectory(prefix='buri-entry-') as temp:
    work = Path(temp)
    for line in (root/'migration/jit-bytecode.sha256').read_text().splitlines():
        digest, name = line.split()
        src = root/name
        if hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            sys.exit('historical model drift ' + name)
        if name.endswith('.sml'):
            shutil.copyfile(src, work/src.name)
    target = 'buriJitEntry021'
    src = root/'hol4'/(target+'Script.sml')
    if hashlib.sha256(src.read_bytes()).hexdigest() != record['model_sha256']:
        sys.exit('guard model drift')
    shutil.copyfile(src, work/src.name)
    trace = json.loads((root/'migration/rv64-entry.json').read_text())
    if (trace['revision'] != lock['commit'] or trace['binary_sha256'] != lock['binary_sha256']
            or trace['kind'] != 'empirical' or trace['production_correctness'] != 'UNKNOWN'
            or trace['segments'] != [19, 22, 9, 18, 18]):
        sys.exit('dispatch scope changed')
    for key, path in [('fixture', 'tests/shen-jit/entry-v021.shen'),
                      ('memory', 'migration/rv64-memory.tsv'),
                      ('exits', 'migration/rv64-exits.tsv'), ('trace', 'migration/rv64-entry.tsv')]:
        if hashlib.sha256((root/path).read_bytes()).hexdigest() != trace[key+'_sha256']:
            sys.exit('dispatch input drift ' + path)
    shutil.copyfile(root/'migration/rv64-entry.tsv', work/'rv64-entry.tsv')
    shutil.copyfile(root/'migration/rv64-exits.tsv', work/'rv64-exits.tsv')
    shutil.copyfile(root/'migration/rv64-memory.tsv', work/'rv64-memory.tsv')
    targets = []
    for model, digest in record['models'].items():
        src = root/'hol4'/(model+'Script.sml')
        if hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            sys.exit('release model drift ' + model)
        shutil.copyfile(src, work/src.name)
        targets.append(model+'Theory.uo')
    # Supplemental ground controls stay separate from the 42 release goals.
    sweep = root/'hol4/buriJitSweep021Script.sml'
    if hashlib.sha256(sweep.read_bytes()).hexdigest() != '280af1d5cc7acf57b16978c02cb0341d6a42e12559af9340f17c271ba08315e5':
        sys.exit('sweep model drift')
    shutil.copyfile(sweep, work/sweep.name)
    targets.append('buriJitSweep021Theory.uo')
    expected = runpy.run_path(str(root/'scripts/production-wave.py'))['prepare'](work)
    subprocess.run([root/'scripts/hol4', '-j2', *targets], cwd=work,
                   check=True, timeout=600)
    def emitted(name):
        goals = {}
        for line in (work/name).read_bytes().splitlines():
            key, term = line.split(b'\t', 1)
            key = key.decode()
            if key in goals:
                sys.exit('duplicate entry goal ' + key)
            goals[key] = hashlib.sha256(term).hexdigest()
        return goals
    goals = emitted('registered.terms')
    if not goals or goals != record['release_goals'] or record['release_goal_status'] != 'UNKNOWN':
        sys.exit('release obligation mismatch')
    checked = emitted('buriJitEntryObligations.terms')
    if checked != {key: goals[key] for key in expected}:
        sys.exit('checked conclusion mismatch')
    log = (work/'.hollogs'/(target+'Theory')).read_text()
    if [line.split()[1] for line in log.splitlines() if line.startswith('BURI_ENTRY_GROUND ')] != record['cases']:
        sys.exit('entry comparisons changed')
    sweep_log = (work/'.hollogs/buriJitSweep021Theory').read_text()
    cases = [line.split()[1] for line in sweep_log.splitlines() if line.startswith('BURI_SWEEP_GROUND ')]
    if cases != ['no_other_cell', 'not_tracked', 'no_retirement', 'shared_owner', 'projection_differs']:
        sys.exit('sweep comparisons changed')
    if inputs != fingerprints():
        sys.exit('replay inputs changed during build')
    result = dict(revision=record['revision'], checked=checked, inputs=inputs,
                  pending=sorted(goals.keys()-checked.keys()),
                  scope='local HOL4 model replay', implementation='UNKNOWN')
    if args.record:
        with tempfile.NamedTemporaryFile(mode='w', dir=snapshot.parent, delete=False) as out:
            json.dump(result, out, sort_keys=True, indent=2)
            out.write('\n')
        Path(out.name).replace(snapshot)
    elif json.loads(snapshot.read_text()) != result:
        sys.exit('replay snapshot differs from fresh HOL4 results')
    print(len(goals), 'typed release goals,', len(checked), 'local model proofs replayed')
    print(json.dumps(result, sort_keys=True))
print('HOL4 ground comparisons passed. Reachability, C correspondence and RV64 execution UNKNOWN.')
