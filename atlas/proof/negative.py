"""Fail closed even when both code renderings are forged together."""
from check import one, validate
from pathlib import Path
import tempfile
src=one(Path('out/system.core'))
cfg=(1,(2,3),1,('delta','wal','binary','pooled'),('local',18400,100,450,450))
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'member1'
    def reject(title,edits,config=cfg):
        for ext in ('.kl','.shen','.cert'):
            s=Path('build/fast/out/member1'+ext).read_text()
            if ext in edits:
                a,b=edits[ext]
                assert a in s
                s=s.replace(a,b,1)
            p.with_suffix(ext).write_text(s)
        try: validate(src,config,p,'sys.member1')
        except (ValueError,KeyError,StopIteration) as e:
            print('REJECT',title,str(e)[:100])
            return
        raise RuntimeError('accepted '+title)
    def forged(title,a,b):
        reject(title,{'.kl':(a,b),'.shen':(a,b)})
    forged('changed effect','nova.perform','nova.invoke')
    forged('changed comparison','< ','= ')
    forged('wrong deployment','18400','18401')
    reject('wrapper only',{'.shen':('nova.perform','nova.invoke')})
    reject('wrong static input',{},(2,*cfg[1:]))
    reject('unjustified assumption',{'.cert':('hole','(q 42)')})
    reject('unknown target',{'.cert':('sys.member1','forged')})
    cert=one(Path('build/fast/out/member1.cert'))
    _,_,rows=cert
    mark=[name for name,(fn,_),_ in rows if fn=='mark']
    reject('wrong recursive specialization',{'.cert':('('+mark[0]+')','('+mark[1]+')')})
    # The base case of mark returns [] without reading the fixed index.
    # Local code therefore still matches, but the caller cannot supply 42.
    reject('false edge premise',{'.cert':('(mark ((q ()) hole hole (q 1)))','(mark ((q ()) hole hole (q 42)))')})

# A genuine Atlas output with valid local call/argument refinements can
# still turn one shared closure into two distinct closure sites.
stem = Path('proof/split/split')
try:
    validate(one(stem.with_suffix('.src')), 7, stem, 'cw.dst')
except ValueError as exc:
    if not str(exc).startswith('closed lambda duplicated in mark:'):
        raise
    print('REJECT', exc)
else:
    raise RuntimeError('accepted cloned closed lambda')

# Two syntactically identical lambdas at distinct source locations are legal.
# Reuse the same emitted bodies but attribute the second to a separate function.
with tempfile.TemporaryDirectory() as tmpdir:
    candidate = Path(tmpdir) / 'distinct'
    for ext in ('.kl', '.shen', '.cert'):
        contents = stem.with_suffix(ext).read_text()
        if ext == '.cert':
            contents = contents.replace('(mark ((q 2)))', '(other ((q 2)))')
        candidate.with_suffix(ext).write_text(contents)
    text = stem.with_suffix('.src').read_text().strip()
    text = text.replace('(call mark (q 2))', '(call other (q 2))')
    candidate.with_suffix('.src').write_text(text[:-1] + ' (other (v) (lambda z z)))')
    validate(one(candidate.with_suffix('.src')), 7, candidate, 'cw.dst')

# The corrected program still specializes mark twice, sharing one site.
fixed = Path('proof/shared/shared')
source = one(fixed.with_suffix('.src'))
validate(one(Path('out/online.core')), source, fixed.with_name('sharedCompiler'), 'fixed.c')
validate(source, 7, fixed, 'fixed.dst')
_, _, rows = one(fixed.with_suffix('.cert'))
calls = [edges for _, (fn, _), edges in rows if fn == 'mark']
sites = [name for name, key, _ in rows if key == ('nova.site0', ())]
if len(sites) != 1 or calls != [tuple(sites), tuple(sites)]:
    raise RuntimeError('expected both keys to use the same nullary site')
