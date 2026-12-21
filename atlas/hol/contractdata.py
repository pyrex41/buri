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
# All identifiers are interned against the same driver vocabulary per program.
initial=alphabet.copy()
def claim(c):
    match c:
        case 'hole': return 'AnyV'
        case ('q',v): return f'(ExactV {lit(v)})'
        case ('shape',a,b): return f'(PairV {claim(a)} {claim(b)})'
        case _: raise ValueError(c)
def pf(t):
    match t:
        case ('use',i,p): return f'(UseC {alphabet[i]} {claim(p)})'
        case ('give',v): return f'(GiveC {lit(v)})'
        case ('emit',a): return f'(EventC {pf(a)})'
        case ('weaken',a): return f'(WeakenC {pf(a)})'
        case ('build',op,a,b) if op in ('cons','more'):
            return f'(BuildC {"T" if op=="cons" else "F"} {pf(a)} {pf(b)})'
        case ('project',op,p,q,a) if op in ('hd','tl'):
            return f'(ProjectC {"T" if op=="hd" else "F"} {claim(p)} {claim(q)} {pf(a)})'
        case _: raise ValueError(t)
def vec(xs): return '['+';'.join(xs)+']'
for name in ['saved','nested']:
    alphabet=initial.copy()
    d=Path('results/contracts/out')
    for sym in atoms(one(d/(name+".core"))): alphabet.setdefault(sym,len(alphabet))
    src=lit(one(d/(name+'.core')))
    key,rows=one(d/(name+'.ir'))
    tag,k,trees=one(d/(name+'.proof'))
    if tag!='atlas-v4' or key!=k: raise ValueError('header')
    out=lit((key,rows,trees))
    req,ctx,(call,fn,arg,(ens,post,chain))=one(d/(name+'.ct'))
    if (req,call,ens,alphabet[fn])!=('requires','call','ensures',186): raise ValueError('edge')
    path=(fn,)
    xs=[]
    while chain[0]=='capture':
        _,origin,x,chain=chain
        if origin!=path: raise ValueError('site')
        xs.append(str(alphabet[x]))
        path=(0,)+path
    if len(chain)!=2 or chain[0]!='return': raise ValueError('leaf')
    context=vec(f'({alphabet[i]},{claim(p)})' for i,p in ctx)
    Path('hol/build/'+name+'.data').write_text('\n'.join([src,out,vec(xs),context,claim(post),pf(arg),pf(chain[1])])+'\n')
