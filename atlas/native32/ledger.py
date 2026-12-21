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
log=(out/'atlasnative-check.log').read_text()
require('PASS AtlasNative\n' in log and not any(x in log for x in
        ('Exception-','Static Errors','error:')), 'HOL reload failed')
proofs={k:' '.join(v.split()) for k,v in
        re.findall(r'^BEGIN (\w+)\n(.*?)\nPASS \1$',log,re.M|re.S)}
require(len(proofs)==32,'missing theorem')
checks={'buri-allocation.log':['PASS live allocation projections and artifact comparison'],
        'buri-contracts.log':['PASS 63 bundles, 10467 paired rows, 18710 dispatch claims',
                              'PASS contract projections and byte comparisons'],
        'buri-live.log':['PASS 49 programs 147 comparisons'],
        'atlascheck-live.log':['ROWS f3 3240','ROWS f2 136','ROWS f1 3','PASS PROJECTIONS']}
checks["native-malformed.log"]=["REJECT "+x for x in "bad-head bad-tail atom empty-item later-bad-head invalid-key".split()]
for name,lines in checks.items():
    require(set(lines)<=set((out/name).read_text().splitlines()),name)
for name,source in [('checker.kl',root/'replay32/checker.kl'),('native.online',root/'results/allocation/out/online.core'),('replay.names',root/'replay32/names')]:
    require((out/name).read_bytes()==source.read_bytes(),name)
files=[f for f in here.iterdir() if f.is_file() and f.name not in ('ledger.json','README.md')]
files += [root/f for f in ('replay32/ledger.json','replay32/checker.kl','buri32/pin.json',
    'import32/source.sml','check32/check.shen','manifest/v18/ledger.json')]
parent=json.loads((root/'replay32/ledger.json').read_text())
for path,digest in parent['sha256'].items():
    require(hashlib.sha256((root/path).read_bytes()).hexdigest()==digest,path)
record=dict(parent='replay32/ledger.json',theory='AtlasNative',upstream=pin['commit'],proved=proofs,
    runtime_tests=checks,
    requirements=['specWF p for the pointwise execution theorem','allocationWF p for specCheck',
                  'unlimited stack and no external interruptions','inputs encoded by wireU',
                  'explicit history witness for arbitrary graphs'],
    discharged=['fn dispatch for cc.select and cc.collect','both curried services linked to the compiled driver',
                'library operations used by the captured checker','malformed witness exception and trap',
                'all ten checker functions','cc.verify KLambda execution equals sc_verify',
                'fixed machineU with five runtime inputs and no host tape staging',
                'accepted executions imply closedBound','online graph walk witness'],
    remaining=['Shen source compiler and ps capture fidelity',
               'agreement of the supplied KLambda library with all native Shen library implementations',
               'native machine code, physical resource limits and file wrappers'],
    sha256={str(f.relative_to(root)):hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(files)})
blob=json.dumps(record,ensure_ascii=False,indent=2)+'\n'
path=here/'ledger.json'
if sys.argv[1:]==['--record']:
    path.write_text(blob)
    (here/'results/hol.txt').write_text(log[log.index('BEGIN symbol_injective'):].split('PASS AtlasNative')[0]+'PASS AtlasNative\n')
require(path.read_text()==blob,'AtlasNative ledger drift')
print('PASS AtlasNative 32 kernel results, 7 Buri source blobs, live projections and regressions')
