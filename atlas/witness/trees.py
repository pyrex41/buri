"""Compute the expected tree from source positions and independent branch facts."""
def derive(x, path, choices):
    if not isinstance(x, tuple):
        return 'lookup'
    op,*args=x
    if op=='q':
        return 'lit'
    def child(i):
        return derive(args[i],(i,)+path,choices)
    if op=='closure':
        return 'origin',path,args[0],derive(args[2],(0,)+path,choices)
    if op=='lambda':
        return 'origin',path,derive(args[1],(0,)+path,choices)
    if op=='perform':
        return 'effect',child(0)
    if op=='if':
        k=choices.get(id(x))
        if k:
            return ('yes' if k==1 else 'no'),child(0),child(k)
        return 'if',child(0),child(1),child(2)
    if op=='call':
        op,args='dispatch',args[1:]
    return (op,*(derive(a,(0,)+(1,)*i+path,choices) for i,a in enumerate(args)))

def lower(x,bound,names,lit):
    if not isinstance(x,tuple):
        return x
    op,*args=x
    if op=='q':
        return lit(args[0],bound)
    if op=='view':
        return lower(args[1],bound,names,lit)
    if op=='lambda':
        return op,args[0],lower(args[1],bound|{args[0]},names,lit)
    if op=='edge':
        key,args,reason=args
        if reason not in ('drive','fold','whistle-generalize'):
            raise ValueError("unknown dispatch")
        op=names[key]
    else:
        op={'apply':'nova.invoke','perform':'nova.perform','then':'do'}.get(op,op)
    return (op,*(lower(a,bound,names,lit) for a in args))

def captures_kl(expr, outer):
    """Does the emitted expression refer to an enclosing runtime slot?"""
    if not isinstance(expr,tuple):
        return expr in outer
    if not expr:
        return False
    op,*args=expr
    if op=='lambda':
        return captures_kl(args[1],outer-{args[0]})
    return any(captures_kl(a,outer) for a in args)

def operator_only(expr, formal):
    """A callback used exclusively as the direct operator cannot expose identity."""
    if not isinstance(expr, tuple):
        return expr != formal
    op,*args=expr
    if op=='q':
        return True
    if op=='lambda':
        return args[0]==formal or operator_only(args[1],formal)
    if op=='apply' and args[0]==formal:
        return operator_only(args[1],formal)
    if op=='call':
        args=args[1:]
    return all(operator_only(a,formal) for a in args)
