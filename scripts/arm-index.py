"""Capture Part B object observations only. No proof or assumption verdict."""
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
TRACES = 'a0 a4 a8 ac a10 a14 a18 a20'.split()
MODULES = ('Adds Decode BridgeValues Bridge Seq FastPath PC BridgeLib '
           'BridgeValues2 FastPathBridge').split()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(work, through):
    sources = {r['path']:r['sha256'] for r in
               json.loads((ROOT/'migration/sources.json').read_text())['files']}
    for subdir,names,prefix in (
            ('instructions/buri_chez_add', TRACES, 'isla.instructions.buri_chez_add.'),
            ('buri', ['BuriArm'+name for name in MODULES[:MODULES.index(through)+1]], 'BuriArm.')):
        for name in names:
            path = ('ports/arm/coq/' if subdir == 'buri' else 'ports/arm/islaris/'+subdir+'/')+name+'.v'
            base = work/subdir/name
            glob = base.with_suffix('.glob')
            obj = base.with_suffix('.vo')
            lines = glob.read_text().splitlines()
            if (digest(ROOT/path) != sources[path] or digest(base.with_suffix('.v')) != sources[path]
                    or lines[1] != 'F'+prefix+name or not obj.stat().st_size):
                raise ValueError(path)
            yield dict(path=path,source=sources[path],state='object observed',
                       object=digest(obj),glob=digest(glob),module=prefix+name,queries=[],
                       declarations=[x for x in lines[2:] if not x.startswith(('R','binder '))],
                       referenced_modules=sorted({x.split()[1] for x in lines[2:] if x.startswith('R')}))


if __name__ == '__main__':
    # Explicit prefixes allow resumption after a later module fails.
    through = sys.argv[2] if len(sys.argv) == 3 else MODULES[-1]
    for record in list(capture(Path(sys.argv[1]), through)):
        print(json.dumps(record,sort_keys=True,separators=(',',':')))
