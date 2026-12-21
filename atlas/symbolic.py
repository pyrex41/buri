"""Generate SMT-LIB obligations from selected expanded Shen core functions."""
import ctypes as C
import ctypes.util
import os
from pathlib import Path
from proof.check import one

core={f:(args,body) for f,args,body in one(Path('out/system.core'))}
class Log: pass
source_log=Log()

def ite(g,a,b):
    if a==b: return a
    if isinstance(a,tuple):
        return tuple(ite(g,x,y) for x,y in zip(a,b,strict=True))
    assert a is not source_log and b is not source_log
    return f'(ite {g} {a} {b})'

def invoke(f,*args):
    # Project the state from finish. Notification safety is checked separately.
    if f=='finish': return args[0]
    if f=='drop' and args[1] is source_log:
        # Newest-first representation. Head term after removing d entries.
        return ((f'(termAt (- n {args[0]}))',),)
    params,b=core[f]
    return evaluate(b,dict(zip(params,args,strict=True)))

def evaluate(e,env):
    if not isinstance(e,tuple): return env[e]
    op,*xs=e
    ev=lambda x:evaluate(x,env)
    if op=='q': return xs[0]
    if op=='call': return invoke(xs[0],*map(ev,xs[1:]))
    if op=='lambda': return lambda x:evaluate(xs[1],{**env,xs[0]:x})
    if op=='apply': return ev(xs[0])(ev(xs[1]))
    if op=='if':
        g=ev(xs[0])
        if g in ('true','false'): return ev(xs[1 if g=='true' else 2])
        return ite(g,ev(xs[1]),ev(xs[2]))
    a=ev(xs[0])
    if op=='cons?': return str(isinstance(a,tuple) and len(a)>0).lower()
    if op=='hd': return a[0]
    if op=='tl': return a[1:]
    b=ev(xs[1])
    if op=='cons': return (a,)+b
    if op=='=' and (isinstance(a,tuple) or a==b or type(a)==type(b)==int):
        return str(a==b).lower()
    if op=='<' and type(a)==type(b)==int: return str(a<b).lower()
    if op=='-' and type(a)==type(b)==int: return a-b
    assert op in ('=','<','+','-')
    return f'({op} {a} {b})'

def solve(script):
    lib=C.CDLL(os.getenv('Z3_LIB') or ctypes.util.find_library('z3') or 'libz3.so.4')
    ptr=C.c_void_p
    def bind(name,ret,*args):
        f=getattr(lib,'Z3_'+name)
        f.restype=ret
        f.argtypes=args
        return f
    cfg=bind('mk_config',ptr)()
    ctx=bind('mk_context',ptr,ptr)(cfg)
    bind('del_config',None,ptr)(cfg)
    try:
        return bind('eval_smtlib2_string',C.c_char_p,ptr,C.c_char_p)(ctx,script.encode()).decode().split()
    finally:
        bind('del_context',None,ptr)(ctx)

def count(xs,op,k):
    return '(+ '+' '.join(f'(ite ({op} {x} {k}) 1 0)' for x in xs)+')'

def obligations():
    tests=[]
    def claim(title,pre,post,expect='unsat'):
        tests.append((title,pre,post,expect))
    # Start as candidate so a granted vote is observable as a role change.
    for empty in (True,False):
        st=('t','v',1,0,'n',() if empty else (('last',),),'c')
        out=invoke('request',1,st,(2,'t','src','m','remote'))
        pre='(and (> src 0) (>= v 0) (>= remote 0) (>= m 0) (>= last 0) '+(
            '(= n 0) (= last 0))' if empty else '(> n 0))')
        grant='(and (or (= v 0) (= v src)) (or (> remote last) (and (= remote last) (>= m n))))'
        claim('RequestVote '+('empty' if empty else 'nonempty'),pre,
              f'(and (= (= {out[2]} 0) {grant}) (= {out[1]} (ite {grant} src v)))')
    st=('t','v',2,1,'n',source_log,'c')
    adv=invoke('advance',st,'idx')
    pre='(and (>= n 0) (>= c 0) (<= c n) (>= idx 0))'
    ref='(ite (and (> idx c) (<= idx n) (= (termAt idx) t)) idx c)'
    claim('current-term commit',pre,f'(= {adv[6]} {ref})')
    claim('mutant omits term guard',pre,f'(= {adv[6]} (ite (and (> idx c) (<= idx n)) idx c))','sat')
    for size in (3,5,7):
        needed=size//2
        peers=tuple(range(2,size+1))
        marks=tuple(f'm{i}' for i in peers)
        new=invoke('mark',peers,marks,'src','idx')
        refmarks=[f'(ite (= src {j}) (ite (> idx {x}) idx {x}) {x})' for j,x in zip(peers,marks)]
        claim(f'{size} distinct monotone marks','true','(and '+' '.join(
            f'(= {x} {y})' for x,y in zip(new,refmarks))+')')
        out,_=invoke('tally',1,needed,st,marks,(5,'t','src','idx'))
        # q has at least k peers at or above it, strictly fewer above.
        bounds=' '.join(f'(and (>= {x} 0) (<= {x} n))' for x in marks)
        rank=f'(and (>= {count(marks,">=","q")} {needed}) (< {count(marks,">","q")} {needed}))'
        expected='(ite (and (> q c) (= (termAt q) t)) q c)'
        claim(f'{size} voter tally vs majority',f'(and {pre} {bounds} {rank})',f'(= {out[6]} {expected})')
    claim('odd majority intersection',
          '(and (>= k 1) (>= a (+ k 1)) (>= b (+ k 1)) (<= (- (+ a b) shared) (+ (* 2 k) 1)))',
          '(> shared 0)')
    # Index equation for suffix reconstruction, with a shared oldest prefix.
    claim('prefix plus delta at any newest-first offset',
          '(and (<= 0 k) (<= k n) (<= k m) (<= 0 j) (< j n) (>= j (- n k)))',
          '(and (= (- n j) (- m (+ (- m k) (- j (- n k))))) (<= (- n j) k))')
    return tests

if __name__=='__main__':
    tests=obligations()
    names='t v src n c last remote m idx q k a b shared j m2 m3 m4 m5 m6 m7'
    smt='(set-logic QF_UFLIA)\n(set-option :timeout 20000)\n(declare-fun termAt (Int) Int)\n'
    smt+=''.join(f'(declare-const {v} Int)\n' for v in names.split())
    for title,pre,post,_ in tests:
        smt+=f'; {title}\n(push)\n(assert {pre})\n(check-sat)\n(assert (not {post}))\n(check-sat)\n(pop)\n'
    Path('results/rules.smt2').write_text(smt)
    answers=solve(smt)
    assert len(answers)==2*len(tests)
    for (title,_,_,expected),sat,answer in zip(tests,answers[::2],answers[1::2],strict=True):
        if (sat,answer)!=('sat',expected): raise ValueError((title,sat,answer))
        print('PASS',title,'premises',sat,'counterexample',answer)
