"""Produce independent replay inputs for all higher-order F2 examples."""
from deep import Path, one, symbols, readstage
from importer import alphabet, atoms, embed
for case,root in [('identity','id'),('closure','clo'),('recursive','loop'),('factory','fixed')]:
    core=one(Path('proof/shared/shared.src') if case=='factory' else Path(f'out/{case}.core'))
    for x in atoms(core):
        symbols.setdefault(x,len(symbols))
    alphabet.update(symbols)
    stem=Path('proof/shared/sharedCompiler') if case=='factory' else Path(f'out/{case}-compiler')
    dst=Path(f'hol/build/{case}F2.data')
    embed(one(Path('out/online.core')),core,stem,'fixed.c' if case=='factory' else root+'.compiler',dst)
    dst.with_suffix('.ast').write_text('\n'.join(readstage(stem)[0])+'\n')
