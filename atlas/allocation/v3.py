"""Check source policy, surviving lexical paths and actual backend lowering."""
from check import require

def marker(bound):
    n=0
    while f'nova.slot{n}' in bound:
        n+=1
    return f'nova.slot{n}'

def verify_classes(source,closed):
    def walk(x):
        if not isinstance(x,tuple) or x[0]=='q':
            return
        op,*args=x
        require(op!='lambda','unclassified lambda')
        if op=='closure':
            policy,v,b=args
            require(policy==('shared' if closed(x) else 'fresh'),'wrong source policy')
            walk(b)
        else:
            for a in args[1:] if op=='call' else args:
                walk(a)
    for _,_,body in source:
        walk(body)

def origins(tree):
    if not isinstance(tree,tuple):
        return
    tag,*args=tree
    if tag=='origin':
        path,policy,body=args
        yield policy,path
        yield from origins(body)
    else:
        for child in args:
            yield from origins(child)

def lower_alloc(expr,bound,names,lit,sites,lexical=False):
    def visit(x,scope):
        if not isinstance(x,tuple):
            return x
        op,*args=x
        if op=='q':
            v,=args
            return lit(v,scope)
        if op=='view':
            return visit(args[1],scope)
        if op=='closure':
            header,v,b=args
            expected=next(sites,None)
            require(expected is not None and header==('q',expected),'allocation header mismatch')
            policy,path=expected
            if policy=='shared':
                return 'lambda',v,visit(b,scope|{v})
            m=marker(scope|{v})
            if lexical:
                return 'let',m,0,('lambda',v,('do',m,visit(b,scope|{v,m})))
            return 'nova.invoke',('lambda',m,('lambda',v,('do',m,visit(b,scope|{v,m})))),0
        require(op!='lambda','missing allocation policy')
        if op=='edge':
            key,args,reason=args
            require(reason in ('drive','fold','whistle-generalize'),'unknown dispatch')
            op=names[key]
        else:
            op={'apply':'nova.invoke','perform':'nova.perform','then':'do'}.get(op,op)
        return (op,*(visit(c,scope) for c in args))
    result=visit(expr,bound)
    require(next(sites,None) is None,'missing closure origin')
    return result
