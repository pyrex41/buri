"""Audit all 32 conclusions. Migrate only residual well-formedness in #31 and #32."""
from pathlib import Path
import hashlib,json,os,sys
here=Path(__file__).resolve().parent
root=here.parents[1]
build=root/os.environ.get('ATLAS_HOL_BUILD','hol/build')
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def require(v,msg):
    if not v:raise SystemExit(msg)
base=here.parent/'v17/targets.json'
require(digest(base)=='8d50c69452cf50b5338c1f8b4259322c55b0c8e90db6cf746eadda99a4b6fb53','v17 drift')
old=json.loads(base.read_text())
rows=old['targets'].copy()
migration=[]
for idx in (30,31):
    before=rows[idx]['statement']
    require(before.count('specWF (specS ')==1,'expected one residual')
    after=before.replace('specWF (specS ','residualWF (specS ')
    rows[idx]=dict(rows[idx],theory='Atlas31',statement=after)
    migration.append(dict(id=idx+1,previous=before,to=after,
        refutation='Atlas31.old_'+('second' if idx==30 else 'third')+'_false',
        reason='The emitted structured keys are disjoint from symbol-named source tables. Use the unchanged residualWF from #30.'))
sources=old['pinned_sources'].copy()
for path in ('manifest/v17/check.py','manifest/v17/ledger.json','hol/allocdata.py','hol/importer.py',
             'hol/vocabulary','proof/check.py','results/allocation/out/online.core','out/online.core','out/system.core'):
    sources.setdefault(path,digest(root/path))
for p in sorted((root/'finish31').iterdir()):
    if p.is_file() and p.name!='README.md':
        sources[str(p.relative_to(root))]=digest(p)
for path,sha in sources.items():require(digest(root/path)==sha,path)
data=dict(version=18,previous_sha256=digest(base),migration=migration,targets=rows,pinned_sources=sources,
    scope={**old['scope'],'31':'All allocationWF interpreters and all data. Exact residual and derivation bundle in linked evalK.',
           '32':'The parsed onlineV3 driver as its own static input. Generator produces exact compiler bundles.'})
blob=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
target=here/'targets.json'
pin=here/'targets.sha256'
if sys.argv[1:]==['--freeze']:
    with target.open('x') as f:f.write(blob)
    with pin.open('x') as f:f.write(digest(target)+'  targets.json\n')
require(target.read_text()==blob and digest(target)==pin.read_text().split()[0],'v18 drift')
(build/'targets-32.txt').write_text(''.join('|'.join([r['theory'] or '-',r['name'],' '.join(r['statement'].split())])+'\n' for r in rows))
print('PASS v18 pins and residual corrections at #31 and #32')
if sys.argv[1:] in (['--audit'],['--record']):
    log=(build/'atlas31-check.log').read_text()
    lines=log.splitlines()
    require(all(s not in log for s in ['Exception-','Static Errors','error:']),'HOL audit error')
    require([s for s in lines if s.startswith('PROVED ')]==['PROVED '+r['name'] for r in rows],'missing exact results')
    require('PASS ATLAS31' in lines and {'REFUTED v17 #31','REFUTED v17 #32','PASS three_projections','PASS self31_machine'} <= set(lines),'incomplete replay')
    ledger=dict(version=18,manifest_sha256=digest(target),migration=migration,
      proved=[r['id'] for r in rows if r['theory']],rechecked=list(range(1,33)),
      open=[r['id'] for r in rows if not r['theory']],
      supporting_theorems=['Atlas31.'+s[5:] for s in lines if s.startswith('PASS ') and s!='PASS ATLAS31'],
      remaining_interfaces=[s for s in json.loads((here.parent/'v17/ledger.json').read_text())['remaining_interfaces'] if s!='specProduces'],
      limits=['Executable decision procedure for specCheck is not established.','Exactness is at the HOL datum boundary. Runtime execution, serialization and native compilation remain separate.'])
    out=here/'ledger.json'
    serial=json.dumps(ledger,indent=2,ensure_ascii=False)+'\n'
    if sys.argv[1:]==['--record']:out.write_text(serial)
    require(out.read_text()==serial,'ledger drift')
    print('PASS ledger replay of all 32 migrated manifest targets')
