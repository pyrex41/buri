"""Extract HOL statements, with explicit human interpretation of scope."""
from pathlib import Path
import hashlib,json,re,sys
here=Path(__file__).resolve().parent
root=here.parents[1]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
old=json.loads((here.parent/'v13/targets.json').read_text())
sources={name:(root/'hol'/(name+'Script.sml')).read_text() for name in ['PublicO', 'ExecO', 'LiveO', 'LinkO', 'RowsO', 'EscapeO']}
t='\n'.join(sources.values())
proofs={n:' '.join(s.split()) for n,s in re.findall(r'^Theorem (\w+):\n(.*?)\nProof\b',t,re.S|re.M)}
defns={n:' '.join(s.split()) for n,s in re.findall(r'^Definition (\w+)_def:\n(.*?)\nEnd',t,re.S|re.M)}
pins={str(p.relative_to(root)):digest(p) for glob in ['base/*.shen','v4/*.shen','proof/stages.shen','hol/*Script.sml','results/v4/out/generator.shen'] for p in sorted(root.glob(glob))}
for s,v in old['pinned_sources'].items():
 if pins[s]!=v:raise ValueError(s)
ledger={
 'theories':{name:re.findall(r'^Theorem (\w+):',src,re.M) for name,src in sources.items()},'statements':proofs,'definitions':defns,
 'scope':'Only #27 migrated. The boundary is the executable HOL frontend over parsed definitions. Its relation to the Shen runtime is tested on transcripts. All public runs have issued derivations. Full alignment remains open.',
 'open_interfaces':['Shen runtime execution of alloc.source','Shen backend correspondence to linkO','specCheck','specRun','specObsEq','specS','specProduces'],
 'obligations':[
 {'goal':'Executable HOL validation, classification, lifting output and driver domain','status':'proved','by':['checkCompleteO','checkSoundO','validationO','correspondenceO','classifiedO','publicWFO']},
 {'goal':'G. Execution of the actual Shen frontend','status':'open','by':['public0O','public13O'],'remaining':['universal Shen execution and symbol encoding correspondence','semantic expansion and lifting']},
 {'goal':'J. Every public run has unique outputs, structural closure and issued proof terms','status':'proved','by':['publicRunsO','publicIssueO']},
 {'goal':'H. Live variables survive pruning and fresh markers are safe given child lowering','status':'proved','by':['liveVarsO','liftO']},
 {'goal':'I. Concrete linker for control, calls, effects, fresh closure chains with source captures and counter maker','status':'proved','by':['issuedWireO','plainRowO','makerO','chainLowerO','alignChainO','chainGraphO','chainRunO','escapeRunO']},
 {'goal':'I/J. All issued rows aligned','status':'open','by':['outstandingO','publicCloseO'],'remaining':['unrestricted primitive folds and views','indirect apply and sequencing','shared padded helpers','closures in arbitrary positions and source capture derivation']},
 {'goal':'H. Emitted Shen corresponds to linkO','status':'open','remaining':['name resolution, path encoding, environments and backend execution']},
 {'goal':'K. Issuance, observations and self-application','status':'open','remaining':['#28 and #29 still quantify over raw programs','graph closure','observation and artifact semantics','self-application']}
 ]}
for item in ledger['obligations']:
 for n in item.get('by',[]):assert n in proofs
out=dict(old,version=14,pinned_sources=pins,ledger=ledger)
out['scope']['27']=ledger['scope']
out['remaining_27']=ledger['obligations']
out['support_27'].update(ledger['theories'])
out['migration']={'id':27,'previous':old['targets'][26]['statement'],'to':'∀src p s r d. publicO src = SOME p ∧ specOnline p s r d ⇒ alignedRowsO p r d ∧ (let k = linkO p r d in closedBound k.srcH k.dstH (netH k) ∧ specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)','reason':'F13 refuteRaw27N excludes faithful raw lowering. Use publicO with a concrete link and require alignment as a conclusion.'}
out['targets'][26]=dict(old['targets'][26],statement='∀src p s r d. publicO src = SOME p ∧ specOnline p s r d ⇒ alignedRowsO p r d ∧ (let k = linkO p r d in closedBound k.srcH k.dstH (netH k) ∧ specUniqueTargets r d ∧ specSitesResolved p r d ∧ specEntry p s r d)')
blob=(json.dumps(out,indent=2,ensure_ascii=False)+'\n').encode()
path=here/'targets.json'
if '--write' in sys.argv:
 path.write_bytes(blob)
 (here/'targets.sha256').write_text(digest(path)+'  targets.json\n')
elif blob!=path.read_bytes():raise ValueError('frozen ledger or source changed')
print('PASS',len(proofs),'supporting statements,',len(pins),'pinned sources')
