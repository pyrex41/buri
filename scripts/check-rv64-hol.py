"""Package byte slices as inert decimal data for ground HOL4 evaluation."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / 'migration/rv64-primitives.json').read_text())
raw = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(raw).hexdigest() != manifest['executable']:
    raise SystemExit('ELF digest mismatch')


def octets(data):
    return ','.join(map(str, data))


with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    for suffix in ('', 'Checks'):
        shutil.copy(root / f'hol4/buriRVPrimitive{suffix}Script.sml', work)
    with (work / 'records.txt').open('w') as out:
        for row in manifest['records']:
            off, addr = row['offset'], row['name_offset']
            name = row['name'].encode('ascii')
            print(off, octets(raw[off:off+16]), addr,
                  octets(raw[addr:addr+len(name)+1]), octets(name), row['arity'], file=out)
    subprocess.run([root / 'scripts/hol4', '-j1', 'buriRVPrimitiveChecksTheory.uo'],
                   cwd=work, check=True, timeout=120)
print('149 ground HOL4 record checks and five negative probes. Runtime correctness UNKNOWN.')
