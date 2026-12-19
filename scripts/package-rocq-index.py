"""Package raw .glob records and query fingerprints. No validity decisions."""
from pathlib import Path
import hashlib
import json
import sys

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def package(root):
    built = root / '_build/rocq'
    files = json.loads((root / 'migration/sources.json').read_text())['files']
    query = {}
    for manifest in sorted((root / '_build/queries').glob('*/SHA256SUMS')):
        lines = manifest.read_text().splitlines()
        if len(lines) != 5:
            continue
        paths = [root / line.split('  ', 1)[1] for line in lines]
        glob, source, obj, request, raw = paths
        if [p.name for p in paths] != [source.stem + ext for ext in ('.glob','.v','.vo')] + ['Inspect.v','raw.log']:
            raise ValueError(manifest)
        if any(digest(p) != line.split()[0] for p,line in zip(paths,lines)):
            raise ValueError(manifest)
        if glob != built / glob.name or obj != built / obj.name:
            raise ValueError(manifest)
        key = str(source.relative_to(root))
        item = dict(request=digest(request), output=digest(raw))
        query.setdefault(key, [])
        if item not in query[key]:
            query[key].append(item)
    for f in files:
        path = f['path']
        record = dict(path=path, source=f['sha256'], state='UNKNOWN')
        if Path(path).parent == Path('rocq') or path == 'tests/shen-jit/JitDiffLib.v':
            base = built / Path(path).stem
            obj = base.with_suffix('.vo')
            glob = base.with_suffix('.glob')
            if obj.is_file() and glob.is_file():
                if digest(base.with_suffix('.v')) != f['sha256'] or digest(root/path) != f['sha256']:
                    raise ValueError('source drift: ' + path)
                lines = glob.read_text().splitlines()
                if lines[1] != 'FBuri.' + base.name:
                    raise ValueError(glob)
                record.update(state='object observed', object=digest(obj), glob=digest(glob),
                              module=lines[1][1:], queries=query.get(path, []),
                              declarations=[x for x in lines[2:] if not x.startswith(('R','binder '))],
                              referenced_modules=sorted({x.split()[1] for x in lines[2:] if x.startswith('R')}))
        yield record

if __name__ == '__main__':
    for record in package(Path(sys.argv[1]).resolve()):
        print(json.dumps(record, sort_keys=True, separators=(',',':')))
