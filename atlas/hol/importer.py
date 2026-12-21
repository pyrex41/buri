"""Shallow embedding. Produce data for replay, never SML commands."""
from pathlib import Path
import sys, itertools, json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from proof.check import parse,one,known,require

def paths(names, prefix=''):
    if len(names)==1:
        return {names[0]:'['+';'.join(prefix)+']'}
    m=len(names)//2
    return paths(names[:m],prefix+'F') | paths(names[m:],prefix+'T')

def vec(xs):
    return '['+';'.join(xs)+']'

def atoms(x):
    if isinstance(x,str): yield x
    if isinstance(x,tuple):
        for a in x: yield from atoms(a)
alphabet={x:i for i,x in enumerate(Path(__file__).with_name('vocabulary').read_text().splitlines())}
for file in [Path("out/online.core"),Path("out/system.core"),*sorted(Path("profiles").glob("*.shen"))]:
    for sym in atoms(one(file)): alphabet.setdefault(sym,len(alphabet))

def embed(src,static,stem,root,dest):
    tag,entry,rows=one(stem.with_suffix('.cert'))
    require((tag,entry)==('atlas-v1',root),'header')
    kl=parse(stem.with_suffix('.kl').read_text())
    target=[(n,a,b) for op,n,a,b in kl if op=='defun']
    require(len(target)==len(rows)==len(kl),'missing equations')
    # One symbol table for the whole proof bundle, including quoted programs.
    symbols=alphabet.copy()
    def lit(x):
        if isinstance(x,tuple):
            v='Nil'
            for a in reversed(x): v=f'(Cell {lit(a)} {v})'
            return v
        if type(x)==int: return f'(Num {str(x).replace("-","~")})'
        require(x in symbols,'unknown literal')
        return f'(Sym {symbols[x]})'
    ops={'hd':'headD','tl':'tailD','=':'equalD','number?':'numberD','cons?':'pairD',
         '+':'addD','-':'subD','*':'mulD','<':'lessD','perform':'effect','simple-error':'fail'}
    def program(defs,low):
        names=[n for n,_,_ in defs]
        require(len(set(names))==len(names),'duplicate')
        addr=paths(names)
        formals={n:args for n,args,_ in defs}
        yield addr,formals
        for name,params,body in defs:
            counter=itertools.count()
            fresh=lambda:'z'+str(next(counter))
            require(len(set(params))==len(params),'duplicate variable')
            def emit(e,env):
                def ret(v): return '(ret '+v+')'
                if not isinstance(e,tuple) or not e:
                    if e in env:
                        require(e!='notify','escaping callback')
                        return ret(env[e])
                    require(low,'free core variable')
                    return ret(lit(e))
                op,*args=e
                if low:
                    if op=='intern': return ret(lit(json.loads(args[0])))
                    if op in addr: op,args='call',[op,*args]
                    else: op={'nova.perform':'perform','nova.invoke':'apply','do':'then'}.get(op,op)
                if op=='q' and not low: return ret(lit(args[0]))
                def closure(a):
                    if a=='notify': return env[a]
                    lam,v,b=a
                    require(lam=='lambda','unsupported closure')
                    z=fresh()
                    return f'(\\{z}:datum. {emit(b,{**env,v:z})})'
                def seq(aa,k,vs=()):
                    if not aa: return k(*vs)
                    z=fresh()
                    return f'(bind {emit(aa[0],env)} (\\{z}:datum. {seq(aa[1:],k,vs+(z,))}))'
                if op=='call':
                    fn,*aa=args
                    data=[]; cb='unused'
                    for p,a in zip(formals[fn],aa,strict=True):
                        if p=='notify': cb=closure(a)
                        else: data.append(a)
                    return seq(data,lambda *vs:f'(recF {addr[fn]} {vec(vs)} {cb})')
                if op=='apply': return seq(args[1:],lambda x:f'({closure(args[0])} {x})')
                if op=='if': return seq(args[:1],lambda x:f'(branch {x} {emit(args[1],env)} {emit(args[2],env)})')
                if op=='then': return seq(args[:1],lambda _:emit(args[1],env))
                if op=='cons': return seq(args,lambda x,y:ret(f'(Cell {x} {y})'))
                return seq(args,lambda *vs:'('+ops[op]+' '+' '.join(vs)+')')
            env={}; tail='av'
            for p in params:
                if p=='notify': env[p]='cb'
                else:
                    env[p]=f'(HD {tail})'
                    tail=f'(TL {tail})'
            yield '(\\(recF:oracle) (ix:bool list) (av:datum list) (cb:callback). '+emit(body,env)+')'
    a,b=program(src,False),program(target,True)
    sa,sf=next(a); ta,tf=next(b)
    lines=[str(len(src)),*a,str(len(target)),*b]
    idx={n:i for i,(n,_,_) in enumerate(rows)}
    require(len(idx)==len(rows),'repeated certificate name')
    for (name,(fn,ps),edges),(n,params,_) in zip(rows,target,strict=True):
        require(n==name and tuple(v for v,p in zip(sf[fn],ps,strict=True) if not known(p))==params,'formals')
        vars=[]
        def pat(p):
            if known(p): return lit(p[1])
            if p=='hole':
                vars.append('w'+str(len(vars)))
                return vars[-1]
            tag,x,y=p
            require(tag=='shape','invalid shape')
            return f'(Cell {pat(x)} {pat(y)})'
        full=[]; dyn=[]; cb='unused'
        for v,p in zip(sf[fn],ps):
            if v=='notify':
                require(p=='hole','static callback')
                cb='handler'; vars.append(cb)
            else:
                full.append(pat(p))
                if not known(p): dyn.append(full[-1])
        quant='!'+ ' '.join(vars)+'. ' if vars else ''
        lines.extend([' '.join(str(idx[k]) for k in edges),
          f'{quant}(gg:oracle) {ta[n]} {vec(dyn)} {cb} = (ff:oracle) {sa[fn]} {vec(full)} {cb}'])
    lines.extend([str(idx[root]),sa['main'],ta[root],lit(static)])
    dest.write_text('\n'.join(lines)+'\n')
    dest.with_suffix('.json').write_text(json.dumps(dict(symbols=symbols,source=sa,residual=ta)))
if __name__=='__main__':
    for stage in sys.argv[1:]:
        if stage in ('generator','system-compiler'):
            online=one(Path('out/online.core'))
            gen=stage=='generator'
            embed(online,online if gen else one(Path('out/system.core')),Path('out')/stage,
                  'nova.gen' if gen else 'sys.compiler',Path('hol/build/'+stage+'.data'))
        else:
            profile,i=stage.split('_'); i=int(i)
            _,ids,opts,dep=one(Path('profiles/'+profile+'.shen'))
            cfg=(i,tuple(j for j in ids if j!=i),len(ids)//2,opts,dep)
            embed(one(Path('out/system.core')),cfg,Path(f'build/{profile}/out/member{i}'),
                  f'sys.member{i}',Path('hol/build/'+stage+'.data'))
