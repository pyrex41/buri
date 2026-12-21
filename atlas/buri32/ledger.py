"""Verify the bridge addendum without changing any previous ledger."""
import hashlib,json,os,re,sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parent
out=root/os.environ.get('ATLAS_HOL_BUILD','hol/build')
def require(ok,why):
    if not ok: raise SystemExit(why)
pin=json.loads((here/'pin.json').read_text())
for name,oid in pin['blobs'].items():
    b=(here/'upstream'/name).read_bytes()
    require(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==oid,name)
log=(out/'atlasburi-check.log').read_text()
require('PASS AtlasBuri\n' in log and not any(x in log for x in
        ('Exception-','Static Errors','error:')), 'HOL reload failed')
proofs={k:' '.join(v.split()) for k,v in
        re.findall(r'^BEGIN (\w+)\n(.*?)\nPASS \1$',log,re.M|re.S)}
require(len(proofs)==22,'missing theorem')
checks={'buri-allocation.log':['PASS live allocation projections and artifact comparison'],
        'buri-contracts.log':['PASS 63 bundles, 10467 paired rows, 18710 dispatch claims',
                              'PASS contract projections and byte comparisons'],
        'buri-live.log':['PASS 49 programs 147 comparisons'],
        'atlascheck-live.log':['ROWS f3 3240','ROWS f2 136','ROWS f1 3','PASS PROJECTIONS']}
for name,lines in checks.items():
    require(set(lines)<=set((out/name).read_text().splitlines()),name)
files=[f for f in here.iterdir() if f.is_file() and f.name not in ('ledger.json','README.md')]
files += [root/f for f in ('import32/ledger.json','import32/source.sml','check32/check.shen',
    'manifest/v18/ledger.json','audit27/open.sml')]
record=dict(parent='import32/ledger.json',theory='AtlasBuri',upstream=pin['commit'],proved=proofs,
    runtime_tests=checks,
    requirements=['allocationWF p for specCheck','abiB P st (unlimited stack, cons and equality)',
                  'closed execution without asynchronous interruption'],
    outside=['Importer and native Shen-JIT correspondence','Selector and collector staging in Atlas',
             'Symbol and procedure IDs are encoded as inert wire data','Physical resource limits'],
    sha256={str(f.relative_to(root)):hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(files)})
blob=json.dumps(record,ensure_ascii=False,indent=2)+'\n'
path=here/'ledger.json'
if sys.argv[1:]==['--record']:
    path.write_text(blob)
    (here/'results/hol.txt').write_text(log[log.index('BEGIN tape_roundtrip'):].split('PASS AtlasBuri')[0]+'PASS AtlasBuri\n')
require(path.read_text()==blob,'AtlasBuri ledger drift')
print('PASS AtlasBuri 22 kernel results, 7 Buri source blobs, live projections and regressions')
