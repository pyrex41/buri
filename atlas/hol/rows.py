"""Untrusted invariant proposals. HOL checks the bodies and all call sites."""
import re
from deep import Path,Reader,one,parse,data,sym,require,core,readstage

def propose(name):
    stem=Path('proof/shared/shared') if name=='factory' else Path('out')/name
    source=one(stem.with_suffix('.src' if name=='factory' else '.core'))
    _,entry,rows=one(stem.with_suffix('.cert'))
    target=parse(stem.with_suffix('.kl').read_text())
    src={n:i for i,(n,_,_) in enumerate(source)}
    dst={n:i for i,(_,n,_,_) in enumerate(target)}
    p=Reader('core',src)
    q=Reader('kl',dst)
    bodies={n:p.expr(b,set(xs)) for n,xs,b in source}
    code={n:q.expr(b,set(xs)) for _,n,xs,b in target}
    clauses=[]
    checks=[]
    keys=[]
    def row(a,b,env='l = r'):
        clauses.append(f'(a = {a} /\\ b = {b} /\\ {env})')
    for n,(fn,ps),links in rows:
        require(all(x=='hole' or (isinstance(x,tuple) and len(x)==2 and x[0]=='q') for x in ps),'unsupported pattern')
        pats=';'.join('Sym 9' if x=='hole' else 'quoteD '+data(x[1]) for x in ps)
        keys.append(f'{src[fn]}\n{dst[n]}\n[{pats}]\n')
        args=[f"d{i}" if x=="hole" else data(x[1]) for i,x in enumerate(ps)]
        dyn=[a for a,x in zip(args,ps) if x=="hole"]
        checks.append(" ".join(dyn)+"\n"+str(src[fn])+"\n"+str(dst[n])+"\n["+";".join(args)+"]\n["+";".join(dyn)+"]\n")
        if n==entry: continue
        _,vs,_=source[src[fn]]
        if all(x=='hole' for x in ps):
            row(bodies[fn],code[n])
        elif all(x[0]=='q' for x in ps):
            fixed=';'.join(f'({sym(x)},{data(v)})' for x,(_,v) in zip(vs,ps,strict=True))
            row(bodies[fn],code[n],f'l = [{fixed}] /\\ r = []')
        else: raise ValueError('mixed row')
    root=next(k for n,k,_ in rows if n==entry)
    require(root[0]=='main' and root[1][0][0]=='q' and root[1][1]=='hole','bad root')
    folder=Path('hol/build')
    require([n for n,_,_ in rows]==list(dst) and len(dst)==len(target),"row order")
    (folder/(name+".keys")).write_text("".join(keys))
    (folder/(name+".checks")).write_text("".join(checks))
    def binders(e):
        if not isinstance(e,tuple) or not e or e[0]=='q': return set()
        return ({e[1]} if e[0]=='lambda' else set()).union(*(binders(t) for t in e[1:]))
    def names(names):
        for n in names:
            require(re.fullmatch('[a-z][a-zA-Z0-9.-]*',n),'bad identifier')
        return '['+';'.join(f'({i},"{n}")' for n,i in names.items())+']'
    scope=set().union(*(set(xs)|binders(b) for _,xs,b in source))
    variables=names({x:sym(x) for x in sorted(scope)})
    (folder/(name+'.names')).write_text('\n'.join([names(src),names(dst),variables,entry])+'\n')
    (folder/(name+'.rows')).write_text('(\\(l:envK) (a:expr) (r:envK) (b:expr). '+' \\/ '.join(clauses)+')\n')
    (folder/(name+'.root')).write_text(f'{src["main"]}\n{dst[entry]}\n{data(root[1][0][1])}\n')
    (folder/(name+'.coreast')).write_text(core(name,source)+'\n')
    (folder/(name+'.ast')).write_text('\n'.join(readstage(stem)[0])+'\n')

for case in ('identity','closure','recursive','factory'): propose(case)
