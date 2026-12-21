"""The only change of proposition from v14 is the allocation precondition of 28."""
from pathlib import Path
import hashlib,json,os,sys
here=Path(__file__).resolve().parent
root=here.parents[1]
build=root/os.environ.get('ATLAS_HOL_BUILD','hol/build')
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def require(v,msg):
    if not v:raise SystemExit(msg)
base=here.parent/'v14/targets.json'
require(digest(base)=='4f477ffaa1ddd7fab4aa8c16901cde66b05957edccad1558e40f2da325cf7250','v14 drift')
old=json.loads(base.read_text())
rows=old['targets'].copy()
before=rows[27]['statement']
rows[26]=dict(rows[26],theory='Atlas27')
rows[27]=dict(rows[27],theory='Atlas28',statement=before.replace('specWF p','allocationWF p',1))
sources={**old['pinned_sources'],**json.loads((root/'finish27/ledger.json').read_text())['inputs']}
for p in sorted((root/'finish28').iterdir()):
    if p.is_file() and (p.suffix=='.sml' or p.name in ('reuse','build','run')):
        sources[str(p.relative_to(root))]=digest(p)
for path,sha in sources.items():require(digest(root/path)==sha,path)
migration=dict(id=28,previous=before,to=rows[27]['statement'],refutation='Atlas28.raw_issuance_false',
    reason='A lexically capturing lambda marked shared passes specWF. Its unique output fails closedBound under linkO. Requiring the existing checkedM allocation policy rules excludes this invalid input. Every publicO success satisfies allocationWF.')
data=dict(version=15,previous_sha256=digest(base),migration=migration,targets=rows,pinned_sources=sources,
    scope={**old['scope'],'27':'publicO to linkO, including all aligned rows and closedBound',
      '28':'All allocationWF programs. All publicO successes satisfy this domain. specCheck is a HOL proposition over supplied artifacts.',
      '29':'Open. Raw specWF is incompatible with issuance. No migration of this target has been made.'})
blob=json.dumps(data,indent=2,ensure_ascii=False)+'\n'
target=here/'targets.json'
pin=here/'targets.sha256'
if sys.argv[1:]==['--freeze']:
    with target.open('x') as f:f.write(blob)
    with pin.open('x') as f:f.write(digest(target)+'  targets.json\n')
require(target.read_text()==blob and digest(target)==pin.read_text().split()[0],'v15 drift')
(build/'targets-28.txt').write_text(''.join('|'.join([r['theory'] or '-',r['name'],' '.join(r['statement'].split())])+'\n' for r in rows))
print('PASS v15 pins and sole statement migration at #28')
if sys.argv[1:] in (['--audit'],['--record']):
    log=(build/'atlas28-check.log').read_text()
    lines=log.splitlines()
    require(all(s not in log for s in ['Exception-','Static Errors','error:']),'HOL audit error')
    require([s for s in lines if s.startswith('PROVED ')]==['PROVED '+r['name'] for r in rows[26:28]],'missing exact results')
    require('PASS ATLAS28' in lines and 'REFUTED v14 #28 with specCheck' in lines,'incomplete replay')
    ledger=dict(version=15,manifest_sha256=digest(target),migration=migration,
      proved=[r['id'] for r in rows if r['theory']],rechecked=[27,28],
      open=[r['id'] for r in rows if not r['theory']],
      supporting_theorems=['Atlas28.'+s[5:] for s in lines if s.startswith('PASS ') and s!='PASS ATLAS28'],
      remaining_interfaces=[s for s in old['ledger']['open_interfaces'] if s!='specCheck'],
      limits=['Executable decision procedure for specCheck is not established.','Target 29 retains the raw domain problem.'])
    out=here/'ledger.json'
    serial=json.dumps(ledger,indent=2,ensure_ascii=False)+'\n'
    if sys.argv[1:]==['--record']:out.write_text(serial)
    require(out.read_text()==serial,'ledger drift')
    print('PASS ledger replay with #29–32 open')
