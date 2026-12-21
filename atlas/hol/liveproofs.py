"""Independent raw term route. No proof constructors translated in Python."""
from pathlib import Path
from importer import one
tags={'q':8,'shape':86,'hole':9,'use':200,'give':201,'build':202,'cons':7,'more':203,
      'emit':204,'project':54,'hd':19,'tl':20,'weaken':205,'x':36,'s':113,'a':57}
def raw(x):
    if isinstance(x,str):return '(Sym %d)'%tags[x]
    if isinstance(x,int):return '(Num %d)'%x
    tail='Nil'
    for a in reversed(x):tail=f'(Cell {raw(a)} {tail})'
    return tail
with open('hol/build/liveproofs.txt','w') as out:
    for name in ['saved','nested']:
        _,_,(_,_,arg,(_,_,leaf))=one(Path('results/contracts/out/'+name+'.ct'))
        while leaf[0]=='capture': leaf=leaf[3]
        if leaf[0]!='return':raise ValueError('return expected')
        print(raw(arg),raw(leaf[1]),file=out,sep='\n')
