"""Feed the pinned image's last 65,740 bytes before its trailer to HOL4."""
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_text())
raw = Path(sys.argv[1]).read_bytes()
if hashlib.sha256(raw).hexdigest() != lock['binary_sha256']:
    raise SystemExit('ELF mismatch')
image = raw[-1365612:]
if hashlib.sha256(image).hexdigest() != lock['image_sha256']:
    raise SystemExit('image mismatch')
# Guard the constants specialized in the ground HOL4 scan.
if struct.unpack_from('<7Q', image, 48) != (14088,117684,35978,7046,12426,83,3284):
    raise SystemExit('section counts changed')
units = struct.unpack('<16435I', image[1012032+35978*8:-16])
with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    for theory in ('Slots','SlotChecks'):
        shutil.copy(root/f'hol4/buriRV{theory}Script.sml', work)
    with (work/'slots.txt').open('w') as stream:
        for i in range(0,len(units),128):
            print(*units[i:i+128],file=stream)
    subprocess.run([root/'scripts/hol4','-j1','buriRVSlotChecksTheory.uo'],
                   cwd=work,check=True,timeout=600)
print('HOL4 ground scan of 16,435 slot units. Relocation and execution UNKNOWN.')
