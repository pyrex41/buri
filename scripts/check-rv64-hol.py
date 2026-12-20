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
    lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_text())
    size = int.from_bytes(raw[-16:-8], 'little')
    image = raw[-size:]
    if (not 136 <= size <= len(raw) or raw[-8:] != b'SJHI-END'
            or hashlib.sha256(image).hexdigest() != lock['image_sha256']):
        raise SystemExit('image mismatch')
    rows = manifest['records']
    if rows[147]['id'] != 'PRIM_RAISE_COND':
        raise SystemExit('wrong image cutoff')
    def blob(path):
        return subprocess.check_output(['git','-C',sys.argv[2],'cat-file','blob',
                                        lock['commit']+':'+path], timeout=20)
    if b'IMAGE_PRIMITIVES = PRIM_RAISE_COND' not in blob('src/runtime/image.c'):
        raise SystemExit('loader cutoff changed')
    (work/'xxhash.h').write_bytes(blob('vendor/xxhash/xxhash.h'))
    subprocess.run(['cc','-I',work,root/'scripts/primitive-hashes.c','-o',work/'hashes'],
                   check=True, timeout=30)
    hashes = subprocess.check_output([work/'hashes',*[r['name'] for r in rows]],
                                     text=True, timeout=10)
    # Build ID slice in the pinned executable. No claim of code reachability.
    fields = [octets(image[:120]), hashes, octets(image[-16:]),
              octets(raw[315784:315816]), str(len(raw)), str(len(raw)-size)]
    (work/'header.txt').write_text('\n'.join(fields)+'\n')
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
print('149 HOL4 record checks, 147-name image checksum and loader layout with boundary probes. Runtime correctness UNKNOWN.')
