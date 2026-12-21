"""Local translation validator. No Shen runtime, optimizer, search or graph construction."""
from pathlib import Path
import re, sys
from collections import Counter

def require(ok, why):
    if not ok:
        raise ValueError(why)

def parse(s):
    stack=[[]]
    for tok in re.findall(r'"[^"\\]*"|[()\[\]]|[^\s"()\[\]]+|"',s):
        if tok in ('(', '['):
            stack.append([tok])
        elif tok in (')', ']'):
            require(len(stack)>1 and stack[-1][0]=={')':'(',']':'['}[tok], 'bad delimiters')
            stack[-2].append(tuple(stack.pop()[1:]))
        else:
            require(tok!='"','bad literal')
            stack[-1].append(int(tok) if re.fullmatch('-?[0-9]+',tok) else tok)
    require(len(stack)==1,'unfinished input')
    return tuple(stack[0])

def one(path):
    x,=parse(path.read_text())
    return x

def known(p):
    return isinstance(p,tuple) and len(p)==2 and p[0]=='q'

def entails(actual,required):
    if required=='hole' or actual==required: return True
    if known(required) or actual=='hole': return False
    if known(actual):
        x=actual[1]
        if not isinstance(x,tuple) or not x: return False
        actual=('shape',('q',x[0]),('q',x[1:]))
    return all(entails(a,r) for a,r in zip(actual[1:],required[1:],strict=True))

def lit(v,bound):
    if isinstance(v,tuple):
        z=()
        if len(v)>=3 and v[-2]=="|":
            z=lit(v[-1],bound)
            v=v[:-2]
        for a in reversed(v): z=('cons',lit(a,bound),z)
        return z
    if v in bound: return ('intern','"'+v+'"')
    return v

def local(op,ps):
    # Only fold total primitive applications to known data.
    # A shape on an unevaluated cons is usable at a strict call boundary only.
    a=ps[0]
    if known(a):
        x=a[1]
        if op=='number?': return ('q',str(type(x)==int).lower())
        if op=='cons?': return ('q',str(isinstance(x,tuple) and bool(x)).lower())
        if isinstance(x,tuple) and x:
            if op=='hd': return ('q',x[0])
            if op=='tl': return ('q',x[1:])
        if len(ps)==2 and known(ps[1]):
            y=ps[1][1]
            if op=='=': return ('q',str(x==y).lower())
            if op=='cons' and isinstance(y,tuple): return ('q',(x,)+y)
            if type(x)==type(y)==int and max(abs(x),abs(y))<2**30:
                if op in ('+','-','*','<'):
                    return ('q',{'+':x+y,'-':x-y,'*':x*y,'<':str(x<y).lower()}[op])
    return 'hole'

def render(x,left,right):
    if isinstance(x,tuple):
        return left+' '.join(render(t,left,right) for t in x)+right
    return str(x)

def closed_form(expr, local=frozenset()):
    """Nova lexical scope. Quoted data and function names are never captures."""
    if not isinstance(expr, tuple):
        return expr in local
    op, *args = expr
    if op == 'q':
        return True
    if op in ('lambda','closure'):
        v, body = args[-2:]
        return closed_form(body, local | {v})
    if op == 'call':
        args = args[1:]
    return all(closed_form(a, local) for a in args)


def validate(source,static,stem,entry,evidence=False,allocation=False):
    if allocation:
        require(evidence, "allocation IR requires derivations")
        from v3 import marker, lower_alloc, origins, verify_classes
        verify_classes(source, closed_form)
    closed_sites = {}
    tag,root,rows=one(stem.with_suffix('.cert'))
    require((tag,root)==('atlas-v1',entry),'wrong entry')
    defs={f:(args,body) for f,args,body in source}
    require(len(source)==len(defs),'duplicate source')
    keys={name:key for name,key,_ in rows}
    require(len(keys)==len(rows) and keys[root]==('main',(('q',static),'hole')),'wrong root assumptions')
    code=parse(stem.with_suffix('.kl').read_text())
    wrapped=parse(stem.with_suffix('.shen').read_text())
    require(wrapped==tuple(('eval-kl',x) for x in code),'Shen wrapper differs')
    require(stem.with_suffix('.kl').read_text()==''.join(render(x,'(',')')+'\n' for x in code),'noncanonical KL')
    require(stem.with_suffix('.shen').read_text()==''.join('(eval-kl '+render(x,'[',']')+')\n' for x in code),'noncanonical Shen')
    reached=set()
    pending=[entry]
    links={n:edges for n,_,edges in rows}
    while pending:
        k=pending.pop()
        if k not in reached:
            reached.add(k)
            pending.extend(links[k])
    require(reached==set(keys),'unused definitions')
    counts=Counter()
    def pattern(p):
        if p=='hole' or known(p): return
        require(isinstance(p,tuple) and len(p)==3 and p[0]=='shape','bad assumption')
        pattern(p[1]); pattern(p[2])
    if evidence:
        from trees import derive,lower,captures_kl,operator_only
        tag,k,trees=one(stem.with_suffix('.proof'))
        irkey,ir=one(stem.with_suffix('.ir'))
        names={v:k for k,v in keys.items()}
        require(tag==('atlas-v4' if allocation==4 else 'atlas-v3' if allocation else 'atlas-v2') and k==irkey==keys[root],'proof header')
        require(len(trees)==len(rows)==len(ir)==len(names),'proof coverage')
    for index,((name,(f,pats),edges),emitted) in enumerate(zip(rows,code,strict=True)):
        choices={}
        require(name==root or re.fullmatch(re.escape(root)+'[0-9]+',name),'bad name')
        params,body=defs[f]
        require(len(set(params))==len(params)==len(pats),'bad formals')
        for p in pats: pattern(p)
        dynamic=tuple(v for v,p in zip(params,pats) if not known(p))
        targets=iter(edges)
        def visit(x,env,bound,observable=True):
            # (KLambda expression, value refinement, safe projection path)
            if not isinstance(x,tuple):
                p=env[x]
                return (lit(p[1],bound) if known(p) else x,p,True)
            op,*args=x
            if op=='q':
                v,=args
                return lit(v,bound),x,True
            if allocation and op=='closure':
                policy,v,b=args
                counts[policy]+=1
                if policy=='shared':
                    require(id(x) not in closed_sites,'duplicated shared site')
                    closed_sites[id(x)]=name
                    return ('lambda',v,visit(b,{**env,v:'hole'},bound|{v})[0]),'hole',False
                m=marker(bound|{v})
                child=visit(b,{**env,v:'hole'},bound|{v,m})[0]
                if allocation==4:
                    return ('let',m,0,('lambda',v,('do',m,child))),'hole',False
                return ('nova.invoke',('lambda',m,('lambda',v,('do',m,child))),0),'hole',False
            if op=='lambda':
                require(not allocation, 'unclassified source lambda')
                v,b=args
                # Each occurrence in the parsed tree is a distinct tuple.
                # Structural equality would merge identical but separate sites.
                if closed_form(x):
                    site = id(x)
                    require(site not in closed_sites,
                            f'closed lambda duplicated in {f}: {closed_sites.get(site)} and {name}')
                    closed_sites[site] = name
                counts['lambda']+=1
                term=('lambda',v,visit(b,{**env,v:'hole'},bound|{v})[0])
                if evidence and observable:
                    require(captures_kl(term,bound) == (not closed_form(x)),
                            f'closure allocation class changed in {name}')
                return term,'hole',False
            if op=='if':
                g,t,e=args
                guard,gp,_=visit(g,env,bound)
                if gp in (('q','true'),('q','false')):
                    choices[id(x)]=1 if gp[1]=='true' else 2
                    counts['branch']+=1
                    return visit(t if gp[1]=='true' else e,env,bound)
                return ('if',guard,visit(t,env,bound)[0],visit(e,env,bound)[0]),'hole',False
            if op=='call':
                target=next(targets)
                fn,needs=keys[target]
                require(args[0]==fn and len(args)==1+len(needs),'wrong callee')
                passed=[]
                formals,callee=defs[fn]
                for arg,need,formal in zip(args[1:],needs,formals,strict=True):
                    observable_arg=not (evidence and isinstance(arg,tuple) and arg[0]=='lambda'
                                        and operator_only(callee,formal))
                    expr,fact,_=visit(arg,env,bound,observable_arg)
                    require(entails(fact,need),f'unjustified specialization {name} -> {target}')
                    if not known(need): passed.append(expr)
                counts['call']+=1
                return (target,*passed),'hole',False
            arity=1 if op in ('hd','tl','number?','cons?','simple-error','perform') else 2
            require(len(args)==arity and (arity==1 or op in ('cons','+','-','*','<','=','apply','then')),'primitive')
            values=[visit(a,env,bound,not (op=="apply" and i==0)) for i,a in enumerate(args)]
            ps=[a[1] for a in values]
            expr=({'perform':'nova.perform','apply':'nova.invoke','then':'do'}.get(op,op),*(a[0] for a in values))
            if op in ('perform','apply','then'): counts[op]+=1
            p=local(op,ps)
            path=False
            if values[0][2] and not known(ps[0]) and ps[0]!='hole':
                if op=='cons?': p=('q','true')
                if op in ('hd','tl'):
                    p=ps[0][1 if op=='hd' else 2]
                    path=True
            if known(p):
                counts['constant']+=1
                return lit(p[1],bound),p,True
            if op=='cons': p=('shape',*ps)
            return expr,p,path
        result=visit(body,dict(zip(params,pats)),set(dynamic))[0]
        if evidence:
            require(trees[index]==derive(body,(f,),choices),f'bad derivation in {name}')
            key,params,expr=ir[index]
            if allocation:
                lowered=lower_alloc(expr,set(dynamic),names,lit,origins(trees[index]),allocation==4)
            else:
                lowered=lower(expr,set(dynamic),names,lit)
            require((key,params)==((f,pats),dynamic) and lowered==result,
                    f'IR differs in {name}')
        require(next(targets,None) is None,'extra edge')
        require(emitted==('defun',name,dynamic,result),f'code mismatch in {name} ({f})')
    print('PASS',stem,len(rows),'equations',dict(counts))

def stages(which="both"):
    online=one(Path('out/online.core'))
    system=one(Path('out/system.core'))
    if which!='compiler': validate(online,online,Path('out/generator'),'nova.gen')
    if which!='generator': validate(online,system,Path('out/system-compiler'),'sys.compiler')

def constant(x):
    if not isinstance(x,tuple) or not x: return x
    op,a,b=x
    require(op=='cons','nonconstant plan')
    return (constant(a),)+constant(b)

def members(profile,path):
    op,ids,options,deploy=one(profile)
    require(op=='sys.project' and ids==tuple(range(1,len(ids)+1)) and len(ids) in (3,5,7),'profile')
    for i in ids:
        cfg=(i,tuple(j for j in ids if j!=i),len(ids)//2,options,deploy)
        stem=path/f'member{i}'
        entry=f'sys.member{i}'
        validate(one(Path('out/system.core')),cfg,stem,entry)
        code={name:(args,expr) for _,name,args,expr in parse(stem.with_suffix('.kl').read_text())}
        args,(op,condition,yes,no)=code[entry]
        require((args,op,condition)==(('frame',),'if',('=','frame',())),'unexpected plan dispatch')
        fn,=yes
        params,value=code[fn]
        require(params==() and constant(value)==one(path/f'plan{i}'),'plan differs from residual')

if __name__=='__main__':
    if len(sys.argv)==1: stages()
    elif len(sys.argv)==2 and sys.argv[1] in ("generator","compiler"): stages(sys.argv[1])
    else: members(Path(sys.argv[1]),Path(sys.argv[2]))
