"""Emit data only. SplitTheory checks the computation, links and observations."""
from pathlib import Path
from deep import one, data, readstage, sym, Reader
from importer import paths, alphabet, embed
from proof.check import validate
alphabet["nova.site0"] = sym("nova.site0")
d = Path('hol/build')
program = one(Path('out/online.core'))
ix = paths([f for f, _, _ in program])
(d/'paths').write_text(''.join(f'{f} {ix[f]} {len(ps)}\n' for f, ps, _ in program))
source = one(d/'split.src')
reader = Reader('core', {f:sym(f) for f,_,_ in source})
(d/'split.orig').write_text('['+';'.join(reader.row(sym(f),ps,b) for f,ps,b in source)+']')
for name in ('split','binder','gen','comp','res','capture','shared'):
    (d/(name+'.datum')).write_text(data(one(d/(name+'.src'))))
for name in ('split','splitCompiler','shared','sharedCompiler'):
    stem = d/name
    entry, defs = one(stem.with_suffix('.ir'))
    stem.with_suffix('.raw').write_text(''.join(data(t)+'\n' for t in (entry,*defs)))
    rows, _ = readstage(stem)
    stem.with_suffix('.ast').write_text('\n'.join(rows)+'\n')
embed(program,source,d/'splitCompiler','cw.c',d/'splitCompiler.data')
fixed = one(d/'shared.src')
validate(fixed, 7, d/'shared', 'fixed.dst')
embed(program, fixed, d/'sharedCompiler', 'fixed.c', d/'sharedCompiler.data')
