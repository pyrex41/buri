"""Pin the v0.21 guard sources and replay ground HOL4 comparisons only."""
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
    subprocess.run([root/'scripts/hol4', '-j2', target+'Theory.uo'], cwd=work,
                   check=True, timeout=300)
    log = (work/'.hollogs'/(target+'Theory')).read_text()
    if [line.split()[1] for line in log.splitlines() if line.startswith('BURI_ENTRY_GROUND ')] != record['cases']:
        sys.exit('entry comparisons changed')
print('HOL4 ground comparisons passed. Reachability, C correspondence and RV64 execution UNKNOWN.')
