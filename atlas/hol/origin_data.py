"""Independently match emitted allocation headers with classified lexical sites."""
from collections import Counter
from importer import Path, one, require
def origins(tree):
    if isinstance(tree,tuple):
        op,*args = tree
        if op=="origin":
            path,policy,body=args
            yield policy,path
            args=[body]
        for a in args:
            yield from origins(a)

def sites(x, path=None):
    if not isinstance(x, tuple):
        return
    op, *args = x
    if op == 'q':
        return
    if op == 'closure':
        tag, binder, body = args
        if path is None:
            q, (policy, pos) = tag
            require(q == 'q', 'unquoted site')
        else:
            policy, pos = tag, path
        require(policy in ('shared', 'fresh'), 'invalid policy')
        yield policy, pos, binder
        yield from sites(body, None if path is None else (0,) + path)
        return
    if op == 'edge':
        args = args[1]
    if op in ('view', 'call'):
        args = args[1:]
    for i, a in enumerate(args):
        step = (i,) if op == 'if' else (0,) + (1,) * i
        yield from sites(a, None if path is None else step + path)

# Erase only payloads that neither HOL traversal inspects.
def erase(x):
    if not isinstance(x, tuple):
        return x
    op, *args = x
    if op == 'q':
        return op, ()
    if op == 'closure':
        return op, args[0], args[1], erase(args[2])
    if op == 'edge':
        return op, (), tuple(map(erase, args[1])), args[2]
    if op == 'view':
        return op, (), erase(args[1])
    return (op, *map(erase, args))

symbols = dict(q=8, closure=167, edge=39, view=38, call=5, perform=43, **{'if':15})
def term(x):
    if isinstance(x, tuple):
        return '(enc [' + ';'.join(map(term,x)) + '])'
    if type(x) is int:
        return '(Num ' + str(x).replace('-', '~') + ')'
    return '(Sym %d)' % symbols.setdefault(x, 1000+len(symbols))

base = Path('results/v4/out')
cases, counts = {}, Counter()
for folder in ('v4', 'graph', 'effects', 'shape', 'contracts'):
    for ir in sorted((Path('results') / folder).rglob('*.ir')):
        src = ir.with_suffix('.core')
        if ir.stem == 'generator' or ir.stem.endswith('-compiler'):
            src = base / 'online.core'
        elif ir.stem.startswith('member'):
            src = base / 'system.core'
        defs = {name:body for name,_,body in one(src)}
        root, rows = one(ir)
        tag, entry, trees = one(ir.with_suffix('.proof'))
        require((tag,entry)==('atlas-v4',root),str(ir))
        counts['artifacts'] += 1
        for (((name,key),_,body),tree) in zip(rows,trees,strict=True):
            counts['rows'] += 1
            source = defs[name]
            actual = list(sites(body))
            require([(pol,z) for pol,z,_ in actual]==list(origins(tree)), 'proof disagreement')
            require(len(set(z for _,z,_ in actual))==len(actual), 'duplicated origin')
            if actual:
                lexical = set(sites(source,(name,)))
                require(set(actual)<=lexical, (ir, name, set(actual)-lexical))
                counts['live_rows'] += 1
                counts.update(pol for pol,_,_ in actual)
                cases[(term((name,)),term(erase(source)),term(erase(body)))] = None
require(counts['artifacts']==51 and counts['rows']==9667 and counts['shared'] and counts['fresh'], counts)
Path('hol/build/origins.data').write_text(''.join('|'.join(row)+'\n' for row in cases))
print('PASS', dict(counts), len(cases), 'distinct live skeletons')
