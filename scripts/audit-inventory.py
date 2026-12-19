"""Index historical assumption requests by compiled reference, without inferring proof validity."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(build):
    rows = runpy.run_path(str(ROOT/'scripts/declaration-queue.py'))['rows']
    known = {r['qualified'] for r in rows() if 'qualified' in r}
    for path in sorted((ROOT/'rocq').glob('Audit*.v')):
        name = path.stem
        glob = build/(name+'.glob')
        obj = build/(name+'.vo')
        log = build/(name+'.log')
        count = ROOT/'rocq/audit.d'/(name+'.count')
        if sha(path) != sha(build.parent.parent/'rocq'/path.name):
            raise ValueError('audit source mismatch '+name)
        refs = {}
        for line in glob.read_text().splitlines():
            if not line.startswith('R'):
                continue
            span, module, scope, ident, kind = line.split()
            target = '.'.join([module]+([] if scope=='<>' else [scope])+[ident])
            refs.setdefault(span[1:], set()).add(target)
        requests = []
        for match in re.finditer(rb"\bPrint\s+Assumptions\s+([\w'.]+)\.", path.read_bytes()):
            span = f'{match.start(1)}:{match.end(1)-1}'
            targets = refs.get(span, set())
            if len(targets) != 1 or not targets <= known:
                raise ValueError((name,span,targets))
            requests.append([span, next(iter(targets))])
        closed = log.read_text().splitlines().count('Closed under the global context')
        if closed != len(requests) or closed != int(count.read_text()):
            raise ValueError('audit count mismatch '+name)
        yield dict(module=name,source=sha(path),glob=sha(glob),object=sha(obj),
                   log=sha(log),closed_lines=closed,requests=requests,
                   evidence='historical_log_counts',hol4_proof='UNKNOWN')


def check(records):
    bindings = set()
    for lane in ('core','jit','audits','recovery','harness'):
        with (ROOT/f'migration/{lane}-818.jsonl').open() as stream:
            for row in map(json.loads,stream):
                if 'object' in row:
                    bindings.add(tuple(row[k] for k in ('module','source','glob','object')))
    rows = runpy.run_path(str(ROOT/'scripts/declaration-queue.py'))['rows']
    known = {r['qualified'] for r in rows() if 'qualified' in r}
    aliases = {'JitLowerEquiv.JitLowerEquiv.'+label: 'Buri.'+target
               for label,target in re.findall(
                   r"^Notation ([\w']+) := ([\w'.]+) \(only parsing\)\.$",
                   (ROOT/'rocq/JitLowerEquiv.v').read_text(), re.M)}
    seen = set()
    if [r['module'] for r in records] != sorted(p.stem for p in (ROOT/'rocq').glob('Audit*.v')):
        raise ValueError('audit module drift')
    for row in records:
        name = row['module']
        src = ROOT/'rocq'/(name+'.v')
        count = int((ROOT/'rocq/audit.d'/(name+'.count')).read_text())
        if (('Buri.'+name,sha(src),row['glob'],row['object']) not in bindings
                or row['source'] != sha(src) or row['closed_lines'] != count
                or len(row['requests']) != count or row['hol4_proof'] != 'UNKNOWN'):
            raise ValueError('audit binding drift '+name)
        raw = src.read_bytes()
        expected = [f'{m.start(1)}:{m.end(1)-1}' for m in
                    re.finditer(rb"\bPrint\s+Assumptions\s+([\w'.]+)\.", raw)]
        if expected != [span for span,_ in row['requests']]:
            raise ValueError('source request drift '+name)
        for span,target in row['requests']:
            lo,hi = map(int,span.split(':'))
            spelling = raw[lo:hi+1].decode()
            alias = aliases.get(spelling) == target
            if (target in seen or target not in known or not 0 <= lo <= hi < len(raw)
                    or not (alias or target.endswith('.'+spelling))):
                raise ValueError((name,span,target))
            seen.add(target)
    print(len(seen),'historical assumption requests. HOL4 proofs UNKNOWN.')


if __name__ == '__main__':
    with (ROOT/'migration/assumptions-818.jsonl').open() as stream:
        records = list(map(json.loads,stream))
    if len(sys.argv) == 2:
        if list(inventory(Path(sys.argv[1]))) != records:
            raise ValueError('historical replay mismatch')
    elif len(sys.argv) != 1:
        sys.exit('usage: audit-inventory.py [BUILD_ROCQ_DIRECTORY]')
    check(records)
