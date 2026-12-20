"""Pin the v0.21 guard sources and replay ground controls and check open HOL4 statements."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
record = json.loads((root/'migration/entry-v021.json').read_text())
lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_text())
if record['revision'] != lock['commit'] or lock['release'] != 'v0.21':
    sys.exit('v0.21 pin mismatch')
for name, digest in record['sources'].items():
    data = subprocess.check_output(['git', '-C', sys.argv[1], 'cat-file', 'blob',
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
    shutil.copyfile(sweep, work/sweep.name)
    targets.append('buriJitSweep021Theory.uo')
    subprocess.run([root/'scripts/hol4', '-j2', *targets], cwd=work,
                   check=True, timeout=300)
    goals = {}
    for line in (work/'buriJitEntryObligations.terms').read_bytes().splitlines():
        name, term = line.split(b'\t', 1)
        key = name.decode()
        if key in goals:
            sys.exit('duplicate entry goal ' + key)
        goals[key] = hashlib.sha256(term).hexdigest()
    if not goals or goals != record['release_goals'] or record['release_goal_status'] != 'UNKNOWN':
        sys.exit('release obligation mismatch')
    print(len(goals), 'typed release goals, proofs UNKNOWN')
    log = (work/'.hollogs'/(target+'Theory')).read_text()
    if [line.split()[1] for line in log.splitlines() if line.startswith('BURI_ENTRY_GROUND ')] != record['cases']:
        sys.exit('entry comparisons changed')
print('HOL4 ground comparisons passed. Reachability, C correspondence and RV64 execution UNKNOWN.')
