"""Repackage source-bound Rocq observations. Does not determine theorem validity."""
from pathlib import Path
import hashlib
import json
import sys

root = Path(sys.argv[1])
targets = Path(__file__).with_name('targets.tsv').read_text().splitlines()
if len(targets) != 41 or len({line.split()[0] for line in targets}) != 41:
    raise ValueError('target inventory')

rows = []
for line in targets:
    src, rel, source, glob, obj, request, output = line.split()
    mod = 'LinuxProcessSemantics.Examples.' + rel[:-2].replace('/', '.')
    base = root / 'tree/_build/default/theories/Examples' / rel
    q = root / 'queries' / mod
    paths = [base.with_suffix('.glob'), root/src, base.with_suffix('.vo'),
             q/'Inspect.v', q/'raw.log']
    manifest = (q/'SHA256SUMS').read_text().splitlines()
    for path, expected in zip(paths, [glob, source, obj, request, output]):
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != expected or f'{actual}  {path.relative_to(root)}' not in manifest:
            raise ValueError(f'hash or manifest mismatch: {path}')
    lines = paths[0].read_text().splitlines()
    if (len(manifest) != 5 or base.read_bytes() != paths[1].read_bytes() or
            lines[:2] != ['DIGEST ' + hashlib.md5(base.read_bytes()).hexdigest(), 'F'+mod]):
        raise ValueError(src)
    rows.append(dict(path=src, source=source, state='object observed', object=obj,
                     glob=glob, module=mod, queries=[dict(request=request, output=output)],
                     declarations=[x for x in lines[2:] if not x.startswith(('R','binder '))],
                     referenced_modules=sorted({x.split()[1] for x in lines[2:] if x.startswith('R')})))
for row in rows:
    print(json.dumps(row, sort_keys=True, separators=(',', ':')))
