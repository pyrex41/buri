"""Only #29 changes its domain in v16. Check every inherited source pin."""
from pathlib import Path
import hashlib,json,os,sys
here=Path(__file__).resolve().parent
root=here.parents[1]
build=root/os.environ.get('ATLAS_HOL_BUILD','hol/build')
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def require(v,msg):
    if not v:raise SystemExit(msg)
base=here.parent/'v15/targets.json'
require(digest(base)=='b2f8ae58f083eed586c8243f59c7b66dec1c8257665e699f031213a07e2b7838','v15 drift')
old=json.loads(base.read_text())
rows=old['targets'].copy()
before=rows[28]['statement']
rows[28]=dict(rows[28],theory='Atlas29',statement=before.replace('specWF p','allocationWF p',1))
sources=old['pinned_sources'].copy()
for path in ('manifest/v15/check.py','manifest/v15/ledger.json'):
    sources[path]=digest(root/path)
for p in sorted((root/'finish29').iterdir()):
    if p.is_file() and (p.suffix=='.sml' or p.name in ('reuse','build','run')):
        sources[str(p.relative_to(root))]=digest(p)
for path,sha in sources.items():require(digest(root/path)==sha,path)
migration=dict(id=29,previous=before,to=rows[28]['statement'],refutation='Atlas29.raw_correctness_false',
    reason='The issuance conjunct contradicts Atlas28.raw_issuance_false on raw specWF. Use exactly the allocationWF domain of #28, covering every publicO success.')
data=dict(version=16,previous_sha256=digest(base),migration=migration,targets=rows,pinned_sources=sources,
    scope={**old['scope'],'29':'Linked evalK for two-input source and one-input residual. All finite adaptive dialogues and all finite event prefixes including during divergence. Clocks are independent.'})
blob=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
target=here/'targets.json'
pin=here/'targets.sha256'
if sys.argv[1:]==['--freeze']:
    with target.open('x') as f:f.write(blob)
    with pin.open('x') as f:f.write(digest(target)+'  targets.json\n')
require(target.read_text()==blob and digest(target)==pin.read_text().split()[0],'v16 drift')
(build/'targets-29.txt').write_text(''.join('|'.join([r['theory'] or '-',r['name'],' '.join(r['statement'].split())])+'\n' for r in rows))
print('PASS v16 pins and sole statement migration at #29')
if sys.argv[1:] in (['--audit'],['--record']):
    log=(build/'atlas29-check.log').read_text()
    lines=log.splitlines()
    require(all(s not in log for s in ['Exception-','Static Errors','error:']),'HOL audit error')
    require([s for s in lines if s.startswith('PROVED ')]==['PROVED '+r['name'] for r in rows[26:29]],'missing exact results')
    require('PASS ATLAS29' in lines and 'REFUTED v15 #29' in lines,'incomplete replay')
    ledger=dict(version=16,manifest_sha256=digest(target),migration=migration,
      proved=[r['id'] for r in rows if r['theory']],rechecked=[27,28,29],
      open=[r['id'] for r in rows if not r['theory']],
      supporting_theorems=['Atlas29.'+s[5:] for s in lines if s.startswith('PASS ') and s!='PASS ATLAS29'],
      remaining_interfaces=[s for s in json.loads((here.parent/'v15/ledger.json').read_text())['remaining_interfaces'] if s not in ('specRun','specObsEq')],
      limits=['Executable decision procedure for specCheck is not established.','No host runtime correspondence or exact self-application result follows from #29.'])
    out=here/'ledger.json'
    serial=json.dumps(ledger,indent=2,ensure_ascii=False)+'\n'
    if sys.argv[1:]==['--record']:out.write_text(serial)
    require(out.read_text()==serial,'ledger drift')
    print('PASS ledger replay with #30–32 open')
