"""Only #30 changes its output predicate in v17. Check every inherited source pin."""
from pathlib import Path
import hashlib,json,os,sys
here=Path(__file__).resolve().parent
root=here.parents[1]
build=root/os.environ.get('ATLAS_HOL_BUILD','hol/build')
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def require(v,msg):
    if not v:raise SystemExit(msg)
base=here.parent/'v16/targets.json'
require(digest(base)=='03ac411c60034e63d36c5c2cefd99b2de86e381644f05608ff22b8dd1012cf53','v16 drift')
old=json.loads(base.read_text())
rows=old['targets'].copy()
before=rows[29]['statement']
rows[29]=dict(rows[29],theory='Atlas30',statement=before.replace('specWF (specS i p)','residualWF (specS i p)',1))
sources=old['pinned_sources'].copy()
for path in ('manifest/v16/check.py','manifest/v16/ledger.json'):
    sources[path]=digest(root/path)
for p in sorted((root/'finish30').iterdir()):
    if p.is_file() and (p.suffix=='.sml' or p.name in ('reuse','build','run')):
        sources[str(p.relative_to(root))]=digest(p)
for path,sha in sources.items():require(digest(root/path)==sha,path)
migration=dict(id=30,previous=before,to=rows[29]['statement'],refutation='Atlas30.source_target_false',
    reason='Every emitted table has a structured root key, impossible for a symbol-named source table. Check the actual unary residual against residualWF. Keep the same observation and input predicates.')
data=dict(version=17,previous_sha256=digest(base),migration=migration,targets=rows,pinned_sources=sources,
    scope={**old['scope'],'30':'Every allocationWF binary interpreter, every datum. Structural residual checks plus exact issuance, certBound semantics and a public recursive selector interpreter.'})
blob=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
target=here/'targets.json'
pin=here/'targets.sha256'
if sys.argv[1:]==['--freeze']:
    with target.open('x') as f:f.write(blob)
    with pin.open('x') as f:f.write(digest(target)+'  targets.json\n')
require(target.read_text()==blob and digest(target)==pin.read_text().split()[0],'v17 drift')
(build/'targets-30.txt').write_text(''.join('|'.join([r['theory'] or '-',r['name'],' '.join(r['statement'].split())])+'\n' for r in rows))
print('PASS v17 pins and sole statement migration at #30')
if sys.argv[1:] in (['--audit'],['--record']):
    log=(build/'atlas30-check.log').read_text()
    lines=log.splitlines()
    require(all(s not in log for s in ['Exception-','Static Errors','error:']),'HOL audit error')
    require([s for s in lines if s.startswith('PROVED ')]==['PROVED '+r['name'] for r in rows[26:30]],'missing exact results')
    require('PASS ATLAS30' in lines and 'REFUTED v16 #30' in lines,'incomplete replay')
    ledger=dict(version=17,manifest_sha256=digest(target),migration=migration,
      proved=[r['id'] for r in rows if r['theory']],rechecked=[27,28,29,30],
      open=[r['id'] for r in rows if not r['theory']],
      supporting_theorems=['Atlas30.'+s[5:] for s in lines if s.startswith('PASS ') and s!='PASS ATLAS30'],
      remaining_interfaces=[s for s in json.loads((here.parent/'v16/ledger.json').read_text())['remaining_interfaces'] if s!='specS'],
      limits=['Executable decision procedure for specCheck is not established.','Runtime correspondence and exact self-application remain open. #31 and #32 still use source specWF on residual outputs.'])
    out=here/'ledger.json'
    serial=json.dumps(ledger,indent=2,ensure_ascii=False)+'\n'
    if sys.argv[1:]==['--record']:out.write_text(serial)
    require(out.read_text()==serial,'ledger drift')
    print('PASS ledger replay with #31–32 open')
