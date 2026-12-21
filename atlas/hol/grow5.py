"""Read actual recursive test artifacts. Emit closed expression data only."""
import sys
from pathlib import Path
sys.path.insert(0,'proof')
from check import one,parse
out=Path('results/graph/out')
src=one(out/'grow.core')
kl=parse((out/'grow.kl').read_text())
tag,root,rows=one(out/'grow.cert')
assert tag=='atlas-v1' and root=='grow.dst'
ids={name:i for i,(name,_,_) in enumerate(src)}
low={f:(2 if name=='grow' and ps==('hole','hole') else ids[name]) for f,(name,ps),_ in rows}
origin={f:ids[name] for f,(name,ps),_ in rows}
assert len(set(low.values()))==3
assert ids=={'main':0,'grow':1} and low[root]==0
bind={s:i for i,s in enumerate(('s','x','n','a','k','y','nova.slot0','nova.slot1'))}
def vec(xs):
    return '['+';'.join(str(i) for i in xs)+']'
def row(f,args,b,target):
    site=20*int((origin if target else ids)[f])
    def spine(xs):
        if not xs:return '(Lit Nil)'
        return f'(More {walk(xs[0])} {spine(xs[1:])})'
    def walk(x):
        nonlocal site
        if type(x)==int:return f'(Lit (Num {x}))'
        if type(x)==str:return f'(Var {bind[x]})'
        op,*xs=x
        if op=='q' and not target:
            n,=xs
            assert type(n)==int
            return walk(n)
        if op=='closure' and not target:
            pol,v,e=xs
            assert pol=='fresh'
            op,xs='lambda',[v,e]
        if op=='lambda':
            v,e=xs
            site+=1
            return f'(Lam {site} (SOME {bind[v]}) {walk(e)})'
        if op=='let' and target:
            v,a,e=xs
            return f'(Local {bind[v]} {walk(a)} {walk(e)})'
        if op in ('if','do'):
            form={'if':'IfK','do':'SeqK'}[op]
            return '('+form+' '+' '.join(map(walk,xs))+')'
        if op=='call' and not target:return f'(Named {ids[xs[0]]} {spine(xs[1:])})'
        if target and op in low:return f'(Named {low[op]} {spine(xs)})'
        prim={'+':'AddK','-':'SubK','=':'EqK'}[op]
        return f'(Prim {prim} {spine(xs)})'
    return f'({(low if target else ids)[f]},{vec(map(bind.get,args))},{walk(b)})'
assert len(src)==2 and len(kl)==len(rows)==3 and all(op=='defun' for op,*_ in kl)
data=[vec(row(f,xs,b,False) for f,xs,b in src),vec(row(f,xs,b,True) for op,f,xs,b in kl)]
Path('hol/build/grow5.data').write_text('\n'.join(data)+'\n')
