"""Replay v9 proofs with the additional, kernel-checked projection rule."""
from pathlib import Path
import sys

def read(name):
    return Path(name+'Script.sml').read_text()

def write(name, text):
    path=Path(name+'Script.sml')
    if '--check' in sys.argv:
        if path.read_text()!=text:
            raise SystemExit(f'{name} is out of date')
    else:
        path.write_text(text)

s=read('ContextualJ').replace('ContextualJ','ContextualK')
s=s.replace('val _=new_theory','open ContextualJTheory BoundsKTheory;\nval _=new_theory')
for name in 'cert closed step guarded clients closed_embedding'.split():
    s=s.replace(name+'Env',name+'Bound')
rule=s[s.index('[~contextual:'):s.index('[~retained:')]
s=s.replace(rule,rule.replace('contextual:','projection:').replace('inferEnvH','inferBoundK')+rule)
step=next(l for l in s.splitlines(True) if 'irule dispatchEnvH' in l)
s=s.replace(step,step.replace('dispatchEnvH','dispatchBoundK')+step)
s=s.replace('embedPlus_Env','embedEnv_Bound').replace('certPlus','certEnv').replace('closedPlus','closedEnv')
s=s.replace(' metis_tac [certBound_retained],',' metis_tac [certBound_contextual],\n metis_tac [certBound_retained],')
write('ContextualK',s)
s=read('ColumnsJ').replace('ColumnsJ','ColumnsK').replace('inferEnvH','inferBoundK')
s=s.replace('open Dispatch5Theory ContextHTheory','open ColumnsJTheory BoundsKTheory Dispatch5Theory ContextHTheory')
s=s[:s.index('Definition historyJ_def')]+s[s.index('Theorem enterJ:'):]
for word in 'shape literal opaque variable view cons recover enter'.split():
    s=s.replace(word+'J',word+'K')
s=s.replace('val _=export_theory();','''Theorem projected_viewK:
 (∀v. satC (inferBoundK r e) v ⇒ holds pat v) ⇒ shapeK r (enc [Sym 38;pat;base]) e
Proof
 simp [shapeK_def] >> rpt strip_tac >> qexists_tac ‘pat’ >> simp [] >> direct "shapeof"
QED
val _=export_theory();''')
write('ColumnsK',s)
s=read('DriverJ').replace('open FreshJTheory','open ContextualKTheory ColumnsKTheory FreshJTheory')
s=s.replace('val _=new_theory "DriverJ";','val _=new_theory "DriverK";\n'+read('FreshJ').split('Theorem abstractionJ:')[1].split('val _=export')[0].join(['Theorem abstractionK:','']))
for word in 'Driver term args args_plan args_cert dispatch call proof synth double induct issued local build close driver shape enter abstraction'.split():
    s=s.replace(word+'J',word+'K')
s=s.replace('certEnv_contextual','certBound_projection').replace('certEnv','certBound').replace('closedEnv','closedBound')
s=s.replace("callK","routeK").replace("open ContextualKTheory","open AllocationIRTheory ContextualKTheory")
write('DriverK',s)
