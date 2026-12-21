"""Encode both sides of live Shen transcripts. No implementation of the frontend."""
from pathlib import Path
import sys,re
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from proof.check import one
hol=root/'hol'
ids={v:i for i,v in enumerate((hol/'vocabulary').read_text().splitlines())}
ids={k:v for k,v in ids.items() if not k.startswith(("nova.site","nova.slot"))}
ids.update(closure=167,slot=900,shared=901,fresh=902)
def sym(x):
    if x not in ids:
        m=re.fullmatch(r'nova\.(slot|site)(\d+)',x)
        n=(2001 if m[1]=="slot" else 2000)+3*int(m[2]) if m else 300+len(ids)
        if n in ids.values():raise ValueError(x)
        ids[x]=n
    return str(ids[x])
def ls(xs):return '['+';'.join(xs)+']'
def datum(x):
    if isinstance(x,tuple):return '(enc '+ls(map(datum,x))+')'
    return '(Num '+str(x)+')' if isinstance(x,int) else '(Sym '+sym(x)+')'
def vs(xs):return ls(map(sym,xs))
ids.update(let=903,ls=904,b=905,c=906,e=907,fifth=908)
s="""open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory RawTheory NamesMTheory ExecOTheory;
val _=new_theory "LiveO";
Theorem siteStepO:
 nextM siteO xs i = if MEM (siteO i) xs then nextM siteO xs (SUC i) else i
Proof irule stepM >> simp [distinctO]
QED
val _=computeLib.del_funs [nextM_def];
val _=computeLib.add_funs [siteStepO];
val _=computeLib.upd_compset intReduce.add_int_compset;
"""
for i,(ds,answer) in enumerate(one(root/'results/o/public.source')):
    a=ls('('+sym(f)+','+vs(v)+','+datum(b)+')' for f,v,b in ds)
    if answer==('reject',):out='NONE'
    else:
        tag,rows=answer
        assert tag=='ok'
        out='SOME '+datum(rows)
    s+=f'Theorem public{i}O:\n publicO {a} = {out}\nProof EVAL_TAC\nQED\n'
s+='val _=export_theory();\n'
p=hol/'LiveOScript.sml'
if '--check' in sys.argv:
    if p.read_text()!=s:raise ValueError('live transcript drift')
else:p.write_text(s)
