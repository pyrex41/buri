"""Run a source-bound v0.21 probe. Output agreement is empirical only."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_text())
repo, binary = sys.argv[1:]
runner = os.environ.get('RV64_RUNNER', 'qemu-riscv64')
image = Path(binary).read_bytes()
if hashlib.sha256(image).hexdigest() != lock['binary_sha256']:
    sys.exit('unexpected v0.21 RV64 executable')
fixture = (root/'tests/shen-jit/entry-v021.shen').read_bytes()
(root/'_build').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root/'_build', prefix='entry-rv64-') as tmp:
    work = Path(tmp)
    # Use only the locked release libraries, including native.shenmod.
    subprocess.run(['git', '-C', repo, '--work-tree='+tmp, 'restore', '--source='+lock['commit'],
                    '--worktree', '--', 'lib'], check=True, timeout=30)
    (work/'entry.shen').write_bytes(fixture)
    (work/'bin').mkdir()
    exe = work/'bin/shen-jit'
    exe.write_bytes(image)
    exe.chmod(0o755)
    result = subprocess.run(([runner] if runner else []) +
                            ['./bin/shen-jit', 'eval', '-m', 'native', '-l', 'entry.shen'],
                            cwd=work, check=True, timeout=100, stdout=subprocess.PIPE)
    rows = [s for s in result.stdout.decode().splitlines() if s.startswith('BURI_')]
    if rows != ['BURI_ENTRY 41 73 73', 'BURI_DYN_BEFORE 9', 'BURI_DYN_AFTER 5']:
        sys.exit('unexpected entry observations: '+repr(rows))
print(json.dumps(dict(kind='empirical', proof='UNKNOWN', revision=lock['commit'],
                      binary_sha256=lock['binary_sha256'], runner=runner or 'native',
                      fixture_sha256=hashlib.sha256(fixture).hexdigest(), observations=rows)))
