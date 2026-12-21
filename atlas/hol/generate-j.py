"""Derive the contextual extension from the frozen relations. HOL checks all output."""
from pathlib import Path
import sys
def read(n):
    return Path(n+'Script.sml').read_text()
def write(n,s):
    path = Path(n+'Script.sml')
    if '--check' in sys.argv:
        if path.read_text() != s:
            raise SystemExit(f'{path} differs from generated theory')
    else:
        path.write_text(s)
s=read('RetainedG').replace('RetainedG','ContextualJ').replace('Plus','Env')
s=s.replace('val _=new_theory','open RetainedGTheory ContextHTheory;\nval _=new_theory')
rule=s[s.index('[~retained:'):s.index('[~mixed:')]
s=s.replace(rule,rule.replace('retained:','contextual:').replace('inferG rest','inferEnvH r rest')+rule)
step=next(line for line in s.splitlines(True) if 'irule dispatchG' in line)
s=s.replace(step,step.replace('dispatchG','dispatchEnvH')+step)
s=s.replace('embedF_Env','embedPlus_Env').replace('certF ','certPlus ').replace('certF_ind','certPlus_ind').replace('closedF ','closedPlus ').replace('closedF_def','closedPlus_def').replace(' metis_tac [certEnv_mixed],',' metis_tac [certEnv_retained],\n metis_tac [certEnv_mixed],')
write('ContextualJ',s)
# Replay the very same derivation induction with the stronger call rule.
v=read("VectorH")
t=read("TreeH")
i=read("InductH")
g=read("GraphH")
s=g.split('val _=new_theory')[0]+'open ContextualJTheory ContextHTheory ColumnsJTheory;\nval _=new_theory "DriverJ";\n'
s+=v[v.index("Definition termH"):v.index("Definition entailsH")]+v[v.index("Theorem dispatchH:"):v.index("val _=export")]
s+=t[t.index('Definition callH'):t.index('Definition opH')]+t[t.index('Inductive proofH'):t.index('val _=export')]
s+=i[i.index('Theorem doubleH'):i.index('val _=export')]
s+=g[g.index('Definition issuedH'):g.index('Definition exampleH')]
s=s.replace('closedPlus','closedEnv').replace('certPlus','certEnv').replace('certEnv_retained','certEnv_contextual')
s=s.replace('entailsH ps (spine5 (prune ps bs))','''LIST_REL (shapeJ t) ys bs ∧ historyJ (Sym i) (LENGTH ys) h ∧
 acalls [T;F;F;F;T;T] [Sym i;enc ys;h] (edgeD (Sym i) ps ys why)''',1)
s=s.replace('fs [entailsH_def] >>','drule_all enterJ >> strip_tac >>')
s=s.replace('entailsH ps (spine5 (prune ps bs))','LIST_REL (shapeJ t) vals bs ∧ historyJ name (LENGTH vals) h')
s=s.replace('callH k name','callH k h name')
for w in 'term args args_plan args_cert dispatch call proof synth double induct issued local build close driver'.split():
    s=s.replace(w+'H',w+'J')

# Add the v4 fresh-slot lowering to the lambda case.
s=s.replace('open ContextualJTheory','open FreshJTheory ContextualJTheory')
s=s.replace('(absH x P)','(absJ x P)')
start=s.index(' (simp [absH_def')
end=s.index(' (simp [termJ_def',start)
s=s[:start]+''' (simp [termJ_def,quoteD_def,enc_def] >> metis_tac [abstractionJ]),
'''+s[end:]
write('DriverJ',s+'val _=export_theory();\n')
