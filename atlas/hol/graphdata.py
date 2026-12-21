from pathlib import Path
from importer import alphabet, atoms, one
v4=Path("results/v4/out")
for sym in atoms(one(v4/'online.core')):
    alphabet.setdefault(sym,len(alphabet))
def lit(x):
    if type(x)==int:
        return f'(Num {x})'
    if isinstance(x,str):
        return f'(Sym {alphabet.setdefault(x,len(alphabet))})'
    t='Nil'
    for a in reversed(x):
        t=f'(Cell {lit(a)} {t})'
    return t
examples=['same','tail','free','split','recur','grow','dead','pool','twins','collide']
with open('hol/build/issue.data','w') as f:
    for name in examples:
        d=Path('results/graph/out') if name in ['same','tail','grow'] else v4
        prog=one(d/(name+'.core'))
        key,rows=one(d/(name+'.ir'))
        tag,k,trees=one(d/(name+'.proof'))
        assert tag=='atlas-v4' and key==k and len(rows)==len(trees)
        for item in [prog,key[1][0][1],(key,rows,trees)]: print(lit(item),file=f)
