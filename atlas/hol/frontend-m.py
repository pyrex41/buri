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
        n=(1000 if m[1]=='slot' else 2000)+int(m[2]) if m else 300+len(ids)
        if n in ids.values():raise ValueError(x)
        ids[x]=n
    return str(ids[x])
def ls(xs):return '['+';'.join(xs)+']'
def datum(x):
    if isinstance(x,tuple):return '(enc '+ls(map(datum,x))+')'
    return '(Num '+str(x)+')' if isinstance(x,int) else '(Sym '+sym(x)+')'
def vs(xs):return ls(map(sym,xs))
s=(hol/'WireMScript.sml').read_text().split('val _=new_theory')[0]+'''open WireMTheory;
val _=new_theory "LiveM";
Definition numNameM_def:
 numNameM (base:num) (i:num)=base+i
End
Theorem nameStepM:
 nextM (numNameM base) xs i =
 if MEM (numNameM base i) xs then nextM (numNameM base) xs (SUC i) else i
Proof irule stepM >> simp [distinctM_def,numNameM_def]
QED
val _=computeLib.del_funs [nextM_def];
val _=computeLib.add_funs [nameStepM];
val _=computeLib.upd_compset intReduce.add_int_compset;
'''
def check(name,i,expr):
    return f'Theorem {name}{i}M:\n {expr}\nProof EVAL_TAC\nQED\n'
for i,(ds,out) in enumerate(one(root/'results/m/frontend.source')):
    a=ls('('+sym(f)+','+vs(v)+','+datum(b)+')' for f,v,b in ds)
    b=ls('('+sym(f)+','+datum(v)+','+datum(b)+')' for f,v,b in out)
    s+=check('source',i,'programM (numNameM 2000) (Sym 901) (Sym 902) '+a+' = '+b)
for i,(v,b,out) in enumerate(one(root/'results/m/frontend.lower')):
    s+=check('lower',i,'wireLowerM (numNameM 1000) (Sym 902) F '+datum(b)+' '+vs(v)+' = '+datum(out))
s+='val _=export_theory();\n'
p=hol/'LiveMScript.sml'
if '--check' in sys.argv:
    if p.read_text()!=s:raise ValueError('live transcript drift')
else:p.write_text(s)
