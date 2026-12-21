"""Record the exact checked result separately from the immutable v14 snapshot."""
from pathlib import Path
import hashlib,json,sys
here=Path(__file__).resolve().parent
root=here.parent
manifest=root/'manifest/v14/targets.json'
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rows=json.loads(manifest.read_bytes())['targets']
row=rows[26]
if row['id']!=27 or row['name']!='worklist_produces_closed_graph':
    raise SystemExit('unexpected target')
log=Path('atlas27-check.log').read_text()
if 'PASS exact #27 closed and kernel checked' not in log.splitlines() or any(x in log for x in ('Exception-', 'Static Errors','error:')):
    raise SystemExit('No successful kernel replay')
inputs=[root/'audit27'/(n+'.sml') for n in 'open root tail prim invert rules'.split()]
inputs+=list(sorted(here.glob('*.sml')))
ledger=dict(manifest_sha256=digest(manifest),target=row['id'],statement=row['statement'],
    theorem='Atlas27Theory.'+row['name'],status='proved',hypotheses=[],
    inputs={str(p.relative_to(root)):digest(p) for p in inputs},
    previous_audit=digest(root/'audit27/obligations-27.json'),
    remaining_targets=[dict(id=r['id'],name=r['name']) for r in rows[27:]],
    scope='The parsed publicO boundary, successful specOnline executions and the modeled linkO. The result does not imply total issuance or execution of the emitted Shen backend.')
saved=here/'ledger.json'
blob=json.dumps(ledger,ensure_ascii=False,indent=2)+'\n'
if sys.argv[1:]==['--record']:
    saved.write_text(blob)
elif sys.argv[1:] or saved.read_text()!=blob:
    raise SystemExit('ledger drift')
print('PASS #27 ledger matches v14 and the checked proof inputs')
