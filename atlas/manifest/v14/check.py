"""Check the frozen plan. Only the HOL audit can mark a theorem proved."""
from pathlib import Path
import hashlib,json,sys
here=Path(__file__).resolve().parent
old=here.parent/'v13'
base=(old/'targets.json').read_bytes()
if hashlib.sha256(base).hexdigest()!=(old/'targets.sha256').read_text().split()[0]: raise ValueError('v13 drift')
blob=(here/'targets.json').read_bytes()
if hashlib.sha256(blob).hexdigest()!=(here/'targets.sha256').read_text().split()[0]:
    raise ValueError('manifest drift')
rows=json.loads(blob)['targets']
for src,digest in json.loads(blob)["pinned_sources"].items():
    if hashlib.sha256((here.parent.parent/src).read_bytes()).hexdigest()!=digest:raise ValueError("source drift "+src)
if [r['id'] for r in rows]!=list(range(1,33)) or len({r['name'] for r in rows})!=32:
    raise ValueError('invalid theorem list')
for a,b in zip(json.loads(base)['targets'],rows,strict=True):
    if a["id"]==27:
        if json.loads(blob)["migration"]["previous"]!=a["statement"]:raise ValueError("wrong migration base")
        a=dict(a,statement='∀src p s r d. publicO src = SOME p ∧ specOnline p s r d ⇒ alignedRowsO p r d ∧ (let k = linkO p r d in closedBound k.srcH k.dstH (netH k) ∧ specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)')
    if b!=a:
        raise ValueError('frozen target changed')
seen=set()
def visit(i,path):
    if i in path or not 1<=i<=32: raise ValueError(('cycle or invalid dependency',path,i))
    if i in seen:return
    for parent in rows[i-1]['depends']:visit(parent,path+[i])
    seen.add(i)
for row in rows:visit(row['id'],[])
if [r['id'] for r in rows if r['theory']]!=list(range(1,27)):raise ValueError('unexpected bindings')
build=old.parent.parent/'hol/build'
build.mkdir(parents=True,exist_ok=True)
lines=['|'.join([r['theory'] or '-',r['name'],' '.join(r['statement'].split())]) for r in rows]
(build/'targets-o.txt').write_text('\n'.join(lines)+'\n')
print('PASS 32 frozen statements, acyclic dependencies')
if '--audit' in sys.argv:
    log=(build/'package-f14.log').read_text().splitlines()
    expected=['PROVED '+r['name'] if r['theory'] else 'SCHEMA '+r['name'] for r in rows]
    if [l for l in log if l.startswith(('PROVED ','SCHEMA '))]!=expected or 'PACKAGE F14 PASS' not in log:
        raise ValueError('incomplete HOL audit')
    result={r['name']:('proved' if r['theory'] else 'open') for r in rows}
    (build/'status-o.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS 26 exact HOL conclusions, 6 open')
