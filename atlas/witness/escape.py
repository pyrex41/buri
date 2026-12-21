import sys
sys.path.insert(0,'proof')
from check import validate,one,Path
out=Path("out")
driver=one(out/'online.core')
for name in ('safe','nested','pinned','raw','old'):
    code=one(out/f'{name}.core')
    validate(driver,code,out/(name+'-compiler'),name+'.comp',True)
    if name in ('safe','nested','pinned'):
        validate(code,'true',out/name,name+'.dst',True)
    else:
        try:
            validate(code,'true',out/name,name+'.dst',True)
        except ValueError as e:
            if 'closure allocation class changed' not in str(e):
                raise
            print('REJECT',name,e)
        else:
            raise AssertionError('accepted lost closure identity')

# Tie the two executable fixtures to the terms in GuardBoundary. This also
# detects a generator that silently substitutes an unoptimized body.
def lifted_fixture(protected, driven):
    body = ('q', 'true')
    if not driven:
        body = ('if', ('q', 'true'), body, 'z')
    if protected:
        body = ('then', 'z', body)
    term = ('lambda', 'z', ('apply', ('lambda', 'z', ('lambda', 'y', body)), 'z'))
    for _ in range(16):
        term = ('then', ('q', 0), term)
    if not driven:
        return (('main', ('s', 'x'), ('call', 'nova.site0')), ('nova.site0', (), term))
    root = ('main', (('q', 'true'), 'hole'))
    site = ('nova.site0', ())
    return root, ((site, (), term), (root, ('x',), ('edge', site, (), 'drive')))

for fixture, protected in [('old', False), ('nested', True)]:
    for suffix, driven in [('core', False), ('ir', True)]:
        if one(out / f'{fixture}.{suffix}') != lifted_fixture(protected, driven):
            raise ValueError(f'{fixture}.{suffix} differs from the modeled helper')
print('PASS both source and residual helper shapes')

def pin_case(driven):
    branch = ('apply', 'y', ('q', 7))
    if not driven:
        branch = ('if', ('q', 'false'), 's', branch)
    body = ('lambda', 's', ('lambda', 'y', ('then', 's', branch)))
    return ('apply', body, ('q', 'true') if driven else 's')

key = ('main', (('q', 'true'), 'hole'))
if one(out / 'pinned.core') != (('main', ('s', 'x'), pin_case(False)),):
    raise ValueError('unexpected pinned input')
if one(out / 'pinned.ir') != (key, ((key, ('x',), pin_case(True)),)):
    raise ValueError('unexpected pinned result')
print('PASS pinned body and actual static argument elimination')
