"""Print an additive recovery snapshot from one or more pinned 8.18 build roots."""
import json
import runpy
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
package = runpy.run_path(str(ROOT/'scripts/package-rocq-index.py'))['package']


def recover(roots):
    data = ROOT/'migration'
    bindings = {f['path']:f['sha256'] for f in json.loads((data/'sources.json').read_text())['files']}
    recovered = {}
    known = {}
    for lane in ('core','jit','audits','harness','recovery'):
        with (data/(lane+'-818.jsonl')).open() as stream:
            for r in map(json.loads, stream):
                if 'object' in r:
                    known.setdefault(r['path'], []).append(r)
                    if lane == 'recovery':
                        recovered[r['path']] = r
    for root in roots:
        for r in package(root.resolve()):
            path = r['path']
            if bindings.get(path) != r['source']:
                raise ValueError('source drift: '+path)
            if 'object' not in r:
                continue
            prior = known.get(path, [])
            if any((s['module'],s['declarations']) != (r['module'],r['declarations']) for s in prior):
                raise ValueError('reconcile declarations: '+path)
            if prior and (not r['queries'] or any(s['queries'] for s in prior)):
                continue
            recovered[path] = r
            known.setdefault(path, []).append(r)
    for path in sorted(recovered):
        yield recovered[path]


if __name__ == '__main__':
    for row in recover(map(Path,sys.argv[1:])):
        print(json.dumps(row, sort_keys=True, separators=(',',':')))
