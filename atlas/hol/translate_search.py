"""Shallow import of the typed ct.search clauses. Reject unsupported syntax.
Lists of evidence implement option by singleton/empty only at ct.pick's boundary.
No external text is copied into ML. The output consists of whitelisted forms.
"""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from proof.check import parse
def forms(src):
    # Keep list data distinct from applications, including singleton lists.
    return parse('\n'.join(l for l in src.splitlines() if not l.startswith(chr(92)*2)).replace('[','[list '))
def checked(xs,ys):
    if xs!=ys: raise ValueError((xs,ys))
def rhs(t):
    if isinstance(t,str):
        return dict(C='ctx',X='i',A='a',B='b',V='v',cons='T',more='F',hd='T',tl='F',E='e',K='k')[t]
    match t:
        case ('list',('list','give','V')):return '[GiveC v]'
        case ('list',):return '[]'
        case ('map',('/.','P',('list','emit','P')),a):return '(MAP EventC '+rhs(a)+')'
        case (op,*args):
            fn,n={'ct.choices':('srcChoices',1),'ct.fetch':('srcFetch',2),'ct.cross':('srcCross',3),
                  'ct.projections':('srcProj',2),'ct.search':('srcSearch',2),'ct.pick':('srcPick',4)}[op]
            checked(len(args),n)
            return '('+fn+' '+' '.join(map(rhs,args))+')'
        case _:raise ValueError(t)
def translate(src):
    choices,cross,select,proj,fetch,search,pick,solve,req,synth=forms(src)
    # Fixed library clauses with their typed HOL translations in ShenOps.sml.
    checked((choices,cross,select,proj,fetch,pick,req,synth),forms((root/'hol/ops.shen').read_text()))
    checked(search[:2],('define','ct.search'))
    rest=search[2:]
    out=[]
    for pattern,exp in [('C [q V]','Lit v'),('C [more A B]','More a b'),
        ('C [cons A B]','Prim ConsK (More a (More b (Lit Nil)))'),('C [perform A]','Prim PerformK (More a (Lit Nil))'),
        ('C [hd A]','Prim HdK (More a (Lit Nil))'),('C [tl A]','Prim TlK (More a (Lit Nil))'),
        ('C X','Var i'),('_ _','other')]:
        checked(rest[:3],forms(pattern+' ->'))
        out.append('(srcSearch ctx ('+exp+') = '+rhs(rest[3])+')')
        rest=rest[4:]
        if pattern=='C X':
            checked(rest[:2],forms('where (symbol? X)'))
            rest=rest[2:]
    checked(rest,())
    checked(solve[:6],('define','ct.solve','C','E','K','->'))
    body,=solve[6:]
    return ('Definition srcSearch_def:\n '+ ' ∧\n '.join(out)+'\nEnd\nDefinition srcSolve_def:\n srcSolve ctx e k = '+rhs(body)+'\nEnd\n')
if __name__=='__main__':
    src=(root/'contracts/search.shen').read_text()
    target=root/'hol/build/ShenSearchScript.sml'
    target.write_text((root/'hol/ShenOps.sml').read_text()+translate(src)+"val _=export_theory();\n")
