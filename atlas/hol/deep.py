"""Independent first-order AST reader for raw Nova residuals and KLambda."""
import itertools, json, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from proof.check import one,parse,require
from importer import alphabet
symbols=alphabet.copy()
def sym(x):
    return symbols.setdefault(x,len(symbols))
def num(x):
    require(-(1<<61)<=x<(1<<61),'invalid fixnum literal')
    return '(Num '+str(x).replace('-','~')+')'
def data(x):
    if type(x)==int: return num(x)
    if isinstance(x,str): return f'(Sym {sym(x)})'
    v='Nil'
    for a in reversed(x): v=f'(Cell {data(a)} {v})'
    return v
prims=dict(zip('hd tl cons? number? cons = + - * < perform simple-error set value'.split(),
               'HdK TlK PairK NumK ConsK EqK AddK SubK MulK LtK PerformK RaiseK SetK ValueK'.split()))
class Reader:
    def __init__(self,kind,names,keys=None):
        self.kind=kind
        self.names=names
        self.keys=keys
        self.sites=itertools.count()
    def expr(self,e,env):
        low=self.kind=='kl'
        if not isinstance(e,tuple) or not e:
            if isinstance(e,str) and e in env: return f'(Var {sym(e)})'
            require(low,'free IR identifier')
            return f'(Lit {data(e)})'
        op,*xs=e
        def walk(x): return self.expr(x,env)
        def args(aa):
            vals=list(map(walk,aa))
            v='(Lit Nil)'
            for t in reversed(vals): v=f'(More {t} {v})'
            return v
        if low and (not isinstance(op,str) or op in env):
            return f'(Invoke {walk(op)} {args(xs)})'
        if op=='lambda':
            x,b=xs
            site=next(self.sites)
            arg=sym(x)
            body=self.expr(b,env|{x})
            return f'(Lam {site} (SOME {arg}) {body})'
        if low:
            if op=='intern':
                v,=xs
                return f'(Lit {data(json.loads(v))})'
            if op=='freeze':
                b,=xs
                return f'(Lam {next(self.sites)} NONE {walk(b)})'
            if op=='let':
                x,a,b=xs
                return f'(Local {sym(x)} {walk(a)} {self.expr(b,env|{x})})'
            if op in self.names:
                return f'(Named {self.names[op]} {args(xs)})'
            op={'nova.invoke':'apply','nova.perform':'perform','do':'then'}.get(op,op)
        else:
            if op=='q':
                v,=xs
                return f'(Quoted {data(v)})'
            if op=='view' and self.kind=='ir':
                _,base=xs
                return f'(View {walk(base)})'
            if op=='edge' and self.kind=='ir':
                key,aa,reason=xs
                require(reason in ('drive','fold','whistle-generalize'),'edge tag')
                return f'(Edge {self.keys[key]} {args(aa)})'
            if op=='call' and self.kind=='core':
                return f'(Named {self.names[xs[0]]} {args(xs[1:])})'
        if op=='apply':
            f,x=xs
            return f'(Invoke {walk(f)} {args([x])})'
        if op in ('then','trap-error','if'):
            tag={'then':'SeqK','trap-error':'Trap','if':'IfK'}[op]
            return '('+tag+' '+' '.join(map(walk,xs))+')'
        return f'(Prim {prims[op]} {args(xs)})'
    def row(self,n,params,b):
        require(len(set(params))==len(params),'duplicate formal')
        return f"({n},[{';'.join(str(sym(x)) for x in params)}],{self.expr(b,set(params))})"

def readstage(stem):
    root,defs=one(stem.with_suffix('.ir'))
    tag,entry,cert=one(stem.with_suffix('.cert'))
    kl=parse(stem.with_suffix('.kl').read_text())
    names={f:i for i,(f,k,edges) in enumerate(cert)}
    keys={k:i for i,(f,k,edges) in enumerate(cert)}
    require(len(keys)==len(names)==len(cert) and keys[root]==names[entry],'root or alias')
    ir,low=Reader('ir',names,keys),Reader('kl',names)
    lines=[]
    for i,((key,ps,b),(op,f,params,body)) in enumerate(zip(defs,kl,strict=True)):
        require(op=='defun' and keys[key]==names[f]==i and ps==params,'link mismatch')
        lines.extend([ir.row(i,ps,b),low.row(i,params,body)])
    require(len(defs)==len(cert),'missing definitions')
    return lines,names[entry]

if __name__=='__main__':
    for stage in sys.argv[1:]:
        if '_' in stage:
            p,i=stage.split('_')
            path=Path(f'build/{p}/out/member{i}')
        else: path=Path('out')/stage
        lines,entry=readstage(path)
        Path('hol/build/'+stage+'.ast').write_text('\n'.join(lines)+'\n')
        print(stage,len(lines)//2,entry)

def core(file,source=None):
    ds=source if source is not None else one(Path('out/'+file+'.core'))
    names={n:i for i,(n,_,_) in enumerate(ds)}
    require(len(names)==len(ds),'duplicate function')
    r=Reader('core',names)
    return '['+';'.join(r.row(names[n],args,b) for n,args,b in ds)+']'
if __name__=='__main__':
    for file in ('closure','system','online','identity','recursive'):
        Path('hol/build/'+file+'.coreast').write_text(core(file)+'\n')
if __name__=='__main__':
    cfg=(1,(2,3),1,('delta','wal','binary','pooled'),('local',18400,100,450,450))
    frame=((0,0,0,0,0,(),0),(0,0),(0,))
    result=((1,1,1,0,0,(),0),(0,0))
    trace=((2,1,1,0,(),0),(0,),(1,0,(2,1,1,0,0)))
    goals=[]
    for x,ret,eff in [((),one(Path('build/fast/out/plan1')),()),(frame,result,trace)]:
        for prog,idx,argv in [('raftSource',0,[cfg,x]),('fast_1_KL',37,[x])]:
            args='(Lit Nil)'
            for a in reversed(argv): args=f'(More (Lit {data(a)}) {args})'
            obs='['+';'.join(map(data,eff))+']'
            goals.append(f'observeK (evalK {prog} 90 [] (Named {idx} {args}) initial) = ({obs}, OK {data(ret)})')
    Path('hol/build/raft.cases').write_text('\n'.join(goals)+'\n')
    Path('hol/build/deep-symbols.json').write_text(json.dumps(symbols,sort_keys=True))
    # Leave the IR unchanged. Feed a forged effect to HOL independently of
    # the structural validator and require a failure in the equation itself.
    lines,_=readstage(Path('out/closure'))
    forged=[]
    for i,row in enumerate(lines):
        forged.append(row.replace('PerformK','RaiseK') if i%2 else row)
    require(lines!=forged,'missing effect mutation')
    Path('hol/build/forged.ast').write_text('\n'.join(forged)+'\n')
