"""Verify the bridge addendum without changing any previous ledger."""
import hashlib,json,os,re,sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parent
out=root/os.environ.get('ATLAS_HOL_BUILD','hol/build')
def require(ok,why):
    if not ok: raise SystemExit(why)
pin=json.loads((root/'buri32/pin.json').read_text())
for name,oid in pin['blobs'].items():
    b=(root/'buri32/upstream'/name).read_bytes()
    require(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==oid,name)
log=(out/'atlasreplay-check.log').read_text()
require('PASS AtlasKLReplay\n' in log and not any(x in log for x in
        ('Exception-','Static Errors','error:')), 'HOL reload failed')
proofs={k:' '.join(v.split()) for k,v in
        re.findall(r'^BEGIN (\w+)\n(.*?)\nPASS \1$',log,re.M|re.S)}
require(len(proofs)==23,'missing theorem')
checks={'buri-allocation.log':['PASS live allocation projections and artifact comparison'],
        'buri-contracts.log':['PASS 63 bundles, 10467 paired rows, 18710 dispatch claims',
                              'PASS contract projections and byte comparisons'],
        'buri-live.log':['PASS 49 programs 147 comparisons'],
        'atlascheck-live.log':['ROWS f3 3240','ROWS f2 136','ROWS f1 3','PASS PROJECTIONS']}
for name,lines in checks.items():
    require(set(lines)<=set((out/name).read_text().splitlines()),name)
for name,source in [('checker.kl',here/'checker.kl'),('native.online',root/'results/allocation/out/online.core'),('replay.names',here/'names')]:
    require((out/name).read_bytes()==source.read_bytes(),name)
files=[f for f in here.iterdir() if f.is_file() and f.name not in ('ledger.json','README.md')]
files += [root/f for f in ('buri32/ledger.json','buri32/pin.json','buri32/cek.sml','buri32/setup',
    'import32/keys','import32/source.sml','check32/engine.sml','check32/check.shen','allocation/ir.shen',
    'base/online.shen','results/allocation/out/online.core','manifest/v18/ledger.json','audit27/open.sml')]
record=dict(parent='buri32/ledger.json',theory='AtlasKLReplay',upstream=pin['commit'],proved=proofs,
    runtime_tests=checks,
    requirements=['allocationWF p','unlimited stack','closed execution without asynchronous interruption',
                  'explicit history witness for arbitrary graphs'],
    discharged=['online.core bytes decode to specSelf','all 56 functions satisfy safeR',
                'successful fragment evaluation is simulated','selector and collector execute inside Buri',
                'one machine fuel threshold for each raw tape','ten native definitions parse and install'],
    remaining=['Shen source to ps output correspondence','native fn and external bindings',
               'native cc.verify execution equals sc_verify','staged tape checks and code generation on the host',
               'native JIT and physical resource limits'],
    sha256={str(f.relative_to(root)):hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(files)})
blob=json.dumps(record,ensure_ascii=False,indent=2)+'\n'
path=here/'ledger.json'
if sys.argv[1:]==['--record']:
    path.write_text(blob)
    (here/'results/hol.txt').write_text(log[log.index('BEGIN fragment_simulation'):].split('PASS AtlasKLReplay')[0]+'PASS AtlasKLReplay\n')
require(path.read_text()==blob,'AtlasKLReplay ledger drift')
print('PASS AtlasKLReplay 23 kernel results, 7 Buri source blobs, live projections and regressions')
