"""Extract HOL statements, with explicit human interpretation of scope."""
from pathlib import Path
import hashlib,json,re,sys
here=Path(__file__).resolve().parent
root=here.parents[1]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
old=json.loads((here.parent/'v12/targets.json').read_text())
sources={name:(root/'hol'/(name+'Script.sml')).read_text() for name in ['InvariantN','ProvenanceN']}
t='\n'.join(sources.values())
proofs={n:' '.join(s.split()) for n,s in re.findall(r'^Theorem (\w+):\n(.*?)\nProof\b',t,re.S|re.M)}
defns={n:' '.join(s.split()) for n,s in re.findall(r'^Definition (\w+)_def:\n(.*?)\nEnd',t,re.S|re.M)}
pins={str(p.relative_to(root)):digest(p) for glob in ['base/*.shen','v4/*.shen','proof/stages.shen','hol/*Script.sml','results/v4/out/generator.shen'] for p in sorted(root.glob(glob))}
# Rebuild the historical inventory without collecting scripts from later packages.
inventory=json.loads((here/"targets.json").read_text())["pinned_sources"]
pins={k:v for k,v in pins.items() if k in inventory}
for s,v in old['pinned_sources'].items():
 if pins[s]!=v:raise ValueError(s)
ledger={
 'theories':{name:re.findall(r'^Theorem (\w+):',src,re.M) for name,src in sources.items()},'statements':proofs,'definitions':defns,
 'scope':'The 32 frozen records are unchanged. Raw #27 fails for links matching shapesL on the shared witness. A theorem for the image of the public frontend is distinct and remains open.',
 'open_interfaces':['specSrc','specDst','specGraph','specCheck','specRun','specObsEq','specS','specProduces'],
 'obligations':[
 {'goal':'Raw #27 under faithful shared lowering','status':'refuted','by':['refuteRaw27N','blockedN']},
 {'goal':'G. Universal execution of Shen through n.expand, validation, classification and helper lifting','status':'open','by':['impossibleImageN'],'remaining':['execution correspondence','lifting semantics']},
 {'goal':'H. Shared body stays closed given child lowering','status':'proved','by':['noNewUsesN','sharedBodyN','sharedFromScanN']},
 {'goal':'H. Live path and policy pairs survive successful modeled driver execution and resolve in the registry','status':'proved','by':['drivingIPairN','successful_onlineIPairN','originPolicyN']},
 {'goal':'H. Actual linker agrees with path IDs and source allocation decisions','status':'open','remaining':['linker correspondence','execution of emitted code']},
 {'goal':'I. Effectful counter maker alignment with stated link equations','status':'proved','by':['alignedCounterN','drivenCounterN','generatedShapeN']},
 {'goal':'I. fundamentalN for arbitrary validated program and actual link','status':'open','remaining':['frontend correspondence','body alignment for all operations and keys','link equations']},
 {'goal':'J. Initialization, preservation given fundamentalN, and extraction','status':'proved','by':['initialN','preserveN','walkN','traverseN','extractN','closeN']},
 {'goal':'J. Row obligation exact for completed runs','status':'proved','by':['frontierN']},
 {'goal':'K. Universal issuance, semantics and projections','status':'open','remaining':['admissible source boundary','concrete observation and artifact definitions','universal graph closure','self-application correspondence']}
 ]}
for item in ledger['obligations']:
 for n in item.get('by',[]):assert n in proofs
out=dict(old,version=13,pinned_sources=pins,ledger=ledger)
out['scope']['27']=ledger['scope']
out['remaining_27']=ledger['obligations']
out['support_27'].update(ledger['theories'])
out['migration']={'id':27,'previous':old['targets'][26]['statement'],'frozen':True}
blob=(json.dumps(out,indent=2,ensure_ascii=False)+'\n').encode()
path=here/'targets.json'
if '--write' in sys.argv:
 path.write_bytes(blob)
 (here/'targets.sha256').write_text(digest(path)+'  targets.json\n')
elif blob!=path.read_bytes():raise ValueError('frozen ledger or source changed')
print('PASS',len(proofs),'supporting statements,',len(pins),'pinned sources')
