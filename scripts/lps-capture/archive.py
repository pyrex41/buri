"""Preflight historical runtime bytes without executing them or promoting evidence."""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('archive', type=Path, help='directory containing lps/ and tmp/')
root = parser.parse_args().archive
manifest = Path(__file__).with_name('archive.json')
failed = False
for item in json.loads(manifest.read_text()):
    path = root / item['path'].lstrip('/')
    pin = manifest.resolve().parents[2] / item['pin']
    if item['sha256'] not in pin.read_text():
        raise SystemExit(f'changed historical pin in {pin}')
    if not path.is_file():
        status = 'missing'
    elif path.stat().st_size > 512 * 1024 * 1024:
        status = 'oversize'
    else:
        digest = hashlib.sha256()
        with path.open('rb') as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                digest.update(chunk)
        status = 'matched' if digest.hexdigest() == item['sha256'] else 'mismatch'
    failed |= status != 'matched'
    print(json.dumps(dict(path=str(path), status=status, sources=len(item['sources']))))
raise SystemExit(int(failed))
