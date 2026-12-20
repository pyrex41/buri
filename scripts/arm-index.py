"""Capture Part B object observations only. No proof or assumption verdict."""
from pathlib import Path
import hashlib
import json
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
TRACES = 'a0 a4 a8 ac a10 a14 a18 a20'.split()
MODULES = ('Adds Decode BridgeValues Bridge Seq FastPath PC BridgeLib '
           'BridgeValues2 FastPathBridge').split()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(src, log):
    refs = {}
    for row in src.with_suffix('.glob').read_text().splitlines():
        if row.startswith('R'):
            span,mod,scope,label,_ = row.split()
            target = '.'.join([mod]+([] if scope == '<>' else [scope])+[label])
            refs.setdefault(span[1:],set()).add(target)
    order = []
    for m in re.finditer(rb'^Print Assumptions ([\w.]+)\.',src.read_bytes(),re.M):
        span = f'{m.start(1)}:{m.end(1)-1}'
        targets = refs.get(span,set())
        if len(targets) != 1:
            raise ValueError((src,span,targets))
        order.append(next(iter(targets)))
    blocks = re.split(r'\n(?=Axioms:|Closed under the global context)',log.read_text())
    blocks = [b for b in blocks if b.startswith(('Axioms:', 'Closed under'))]
    if not order or len(set(order)) != len(order) or len(order) != len(blocks):
        raise ValueError('ambiguous audit '+str(src))
    dependencies = {}
    for name,block in zip(order,blocks,strict=True):
        if block.startswith('Closed under the global context'):
            dependencies[name] = []
        else:
            names = set(re.findall(r'^([A-Za-z_][\w.]*)(?: :|$)',block,re.M))
            if not names:
                raise ValueError('unrecognized audit block '+name)
            dependencies[name] = sorted(names)
    return dict(log=digest(log),printed_assumptions=dependencies)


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
            evidence = audit(base.with_suffix('.v'),work/(name+'.log')) if subdir == 'buri' else None
            yield dict(audit=evidence,path=path,source=sources[path],state='object observed',
                       object=digest(obj),glob=digest(glob),module=prefix+name,queries=[],
                       declarations=[x for x in lines[2:] if not x.startswith(('R','binder '))],
                       referenced_modules=sorted({x.split()[1] for x in lines[2:] if x.startswith('R')}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('through', nargs='?', default=MODULES[-1], choices=MODULES)
    parser.add_argument('--queries', type=Path)
    parser.add_argument('--root', type=Path, default=ROOT)
    args = parser.parse_args()
    ROOT = args.root
    records = list(capture(args.work, args.through))
    if args.queries:
        from arm_queries import snapshot
        for record in records:
            record['queries'] = [snapshot(record, args.queries)]
    for record in records:
        print(json.dumps(record,sort_keys=True,separators=(',',':')))
