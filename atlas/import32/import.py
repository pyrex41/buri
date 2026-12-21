"""Translate the cc.verify fragment into recursive HOL equations.
Input is the exact program loaded by the test harness. Reject unsupported forms.
"""
import re, sys
from pathlib import Path
from dataclasses import dataclass

@dataclass
class Cell:
    a: object
    b: object

def parse(text):
    tokens=iter(re.findall(r'"[^"]*"|[()\[\]|]|[^\s()\[\]|"]+',text))
    def read(t):
        if t not in ('(', '['):
            if t in (')',']','|'): raise ValueError(t)
            return t
        parts=[]
        end=')' if t=='(' else ']'
        tail='nil'
        for tok in tokens:
            if tok==end: break
            if tok=='|' and t=='[':
                tail=read(next(tokens))
                if next(tokens)!=']': raise ValueError('improper list')
                break
            parts.append(read(tok))
        else: raise ValueError('unclosed form')
        if t=='(': return parts
        for part in reversed(parts): tail=Cell(part,tail)
        return tail
    return [read(t) for t in tokens]

symbols={'nil':'Nil','hole':'(Sym 9)','shape':'(Sym 86)','q':'(Sym 8)',
         'main':'(Sym 2)','true':'T','false':'F'}
clock=False
clocked=['cc.edges','cc.rows','cc.verify']
def fname(name):
    if clock and name in clocked: return 'exec_'+name[3:]+' fuel'
    if name not in names: raise ValueError(name)
    return 'sc_'+name[3:]
def expr(e):
    if isinstance(e,Cell): return f'(Cell {expr(e.a)} {expr(e.b)})'
    if isinstance(e,str):
        if e[0].isupper(): return 'z'+e
        return symbols[e]
    op,*a=e
    if op=='trap-error' and a[1:]==[['/.','Err','false']]:
        return expr(a[0]) # no successful return on error
    if op=='let' and len(a)==3: return f'(let {expr(a[0])} = {expr(a[1])} in {expr(a[2])})'
    if op=='map' and a[0]==['fn','hd'] and len(a)==2: return f'(enc (MAP shHead (argsK {expr(a[1])})))'
    if op=='=' and len(a)==2 and isinstance(a[1],list) and a[1][0]=='cc.select':
        if clock:
            return '(run onlineV3 fuel [F;F;F;T;T;F] ['+';'.join(map(expr,a[1][1:]))+'] unused = ret '+expr(a[0])+')'
        return 'acalls [F;F;F;T;T;F] ['+';'.join(map(expr,a[1][1:]))+'] '+expr(a[0])
    if clock and op=='cc.collect':
        return '(run onlineV3 fuel [F;F;T;F;F] ['+';'.join(map(expr,a))+'] unused)'
    if op=='cc.collect': return 'acalls [F;F;T;F;F] ['+';'.join(map(expr,a))+'] result'
    if op=='cc.cover' and isinstance(a[0],list) and a[0][0]=='cc.edges' and len(a)==2:
        if clock: return '(case '+expr(a[0])+' of ([], OK res) => sc_cover res '+expr(a[1])+' | _ => F)'
        return '(∃res. '+expr(a[0])[:-1]+' res) ∧ sc_cover res '+expr(a[1])+')'
    args=list(map(expr,a))
    if op in ('and','or','=','<'):
        return '('+{'and':' ∧ ','or':' ∨ ','=':' = ','<':' < '}[op].join(args)+')'
    if op=='if': return '(if %s then %s else %s)'%tuple(args)
    if op=='length': return '(LENGTH (argsK %s))'%tuple(args)
    if op=='not': return '(¬%s)'%tuple(args)
    if op=='element?': return '(MEM %s (argsK %s))'%tuple(args)
    return '('+fname(op)+' '+' '.join(args)+')'

def emit(name,body):
    n=body.index('->')
    clauses=[]
    while body:
        if body[n]!='->': raise ValueError(name)
        clauses.append((body[:n],body[n+1]))
        body=body[n+2:]
    lines=[]
    for i,(pats,rhs) in enumerate(clauses):
        seen=set()
        guards=[]
        def pattern(p):
            if isinstance(p,Cell): return '(Cell '+pattern(p.a)+' '+pattern(p.b)+')'
            if p=='_': return '_'
            if p in ('hole','q','shape'):
                if clauses[-1]!=(['_'],'false'): raise ValueError('atom guard')
                guards.append('tag = '+symbols[p][5:-1])
                return '(Sym tag)'
            if p[0].isupper():
                if p in seen:
                    guards.append(expr(p)+' = '+expr(p)+'Again')
                    return expr(p)+'Again'
                seen.add(p)
            return expr(p)
        lhs=fname(name)+' '+' '.join(map(pattern,pats))
        if name=='cc.edges' and not clock: lhs+=' result'
        val=expr(rhs)
        if guards:
            fail='F'
            if name!='cc.pattern' and clauses[i+1][1]!='false':
                # The cc.key miss continues at the tail of the source table.
                if name!='cc.key' or clauses[i+1]!=([Cell('_','Ds'),'K'],['cc.key','Ds','K']):
                    raise ValueError(name)
                if pats!=[Cell(Cell('F',Cell('Ns',Cell('_','nil'))),'_'),Cell('F',Cell('Ps','nil'))]:
                    raise ValueError(pats)
                lhs=lhs.replace(' Nil))) _)',' Nil))) zDs)')
                fail='(sc_key zDs (Cell zFAgain (Cell zPs Nil)))'
            val='(if '+' ∧ '.join(guards)+' then '+val+' else '+fail+')'
        lines.append('('+lhs+' = '+val+')')
    if name=='cc.distinct': lines.append('(sc_distinct _ = F)')
    print('val '+fname(name).split()[0]+'Eq=Define ‘\n '+' ∧\n '.join(lines)+'’;')

src=Path(sys.argv[1]).read_text()
defs=parse('\n'.join(l for l in src.splitlines() if not l.startswith(chr(92)*2)))
names=['cc.'+s for s in 'pattern pats key history path edges cover rows distinct verify'.split()]

def normalize(x):
    """Decode the Shen reader's macro expansion for the ten imported definitions."""
    if not isinstance(x,list): return x
    if not x: return 'nil'
    if x[0]=='cons' and len(x)==3: return Cell(normalize(x[1]),normalize(x[2]))
    if x[0]=='lambda' and len(x)==3:
        if x[2]==['hd',x[1]]: return ['fn','hd']
        return ['/.',x[1],normalize(x[2])]
    if isinstance(x[0],list):
        args=[]
        while len(x)==2 and isinstance(x[0],list):
            args.insert(0,normalize(x[1]))
            x=x[0]
        if x not in (['fn','cc.collect'],['fn','cc.select']) or len(args)!=3:
            raise ValueError('unexpected curried call')
        return [x[1]]+args
    if x[0]=='and' and len(x)==3 and isinstance(x[2],list) and x[2][0]=='and':
        return ['and',normalize(x[1])]+normalize(x[2])[1:]
    return list(map(normalize,x))

if len(sys.argv)==3:
    [reader]=parse(Path(sys.argv[2]).read_text())
    imported=[normalize(d) for d in reader if d[:2] and d[1] in names]
    if imported != [d for d in defs if d[1] in names]:
        raise ValueError('native reader disagrees with source parse')
    defs=imported

print('val shHeadEq=Define ‘shHead (Cell a b)=a ∧ shHead _=Nil’;')
for name in names:
    [definition]=[d for d in defs if d[:2]==['define',name]]
    emit(name,definition[2:])

clock=True
for name in clocked:
    [definition]=[d for d in defs if d[:2]==['define',name]]
    emit(name,definition[2:])
