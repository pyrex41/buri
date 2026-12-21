"""Verify the addendum against a fresh HOL session and current source files."""
from pathlib import Path
import hashlib,json,os,re,sys
here=Path(__file__).resolve().parent
root=here.parent
out=root/os.environ.get('ATLAS_HOL_BUILD','hol/build')
def require(test,message):
    if not test: raise SystemExit(message)
log=(out/'atlasshen-check.log').read_text()
require('PASS AtlasShen\n' in log and not any(x in log for x in
        ('Exception-','Static Errors','error:')), 'HOL reload failed')
proofs={k:' '.join(v.split()) for k,v in
        re.findall(r'^BEGIN (\w+)\n(.*?)\nPASS \1$',log,re.M|re.S)}
require(len(proofs)==19,'missing theorem')
require((out/'check-import.sml').read_bytes()==(here/'source.sml').read_bytes(),'import drift')
files=[f for f in here.iterdir() if f.is_file() and f.name not in ('ledger.json','README.md')]
files += [root/f for f in ('check32/ledger.json','check32/check.shen','check32/engine.sml',
    'hol/vocabulary','hol/importer.py','results/allocation/out/online.core')]
def digest(f): return hashlib.sha256(f.read_bytes()).hexdigest()
data=dict(parent='check32/ledger.json',theory='AtlasShen',proved=proofs,
    source='check32/check.shen',entry='cc.verify',
    tests=(out/'atlasshen-import.log').read_text().splitlines(),
    limits=['Trusted restricted importer and Shen reader normalization.',
            'The runtime theorem concerns HOL run onlineV3 and imported checker equations.',
            'Native compilation, JIT, boot bindings and parsing are outside HOL.',
            'General specCheck equivalence still quantifies the raw history witness.'],
    sha256={str(f.relative_to(root)):digest(f) for f in sorted(files)})
blob=json.dumps(data,ensure_ascii=False,indent=2)+'\n'
path=here/'ledger.json'
if sys.argv[1:]==['--record']:
    path.write_text(blob)
    (here/'results/hol.txt').write_text(log[log.index('BEGIN pattern_equivalence'):].split('PASS AtlasShen')[0]+'PASS AtlasShen\n')
require(path.read_text()==blob,'AtlasShen ledger drift')
print('PASS AtlasShen 19 kernel results')
