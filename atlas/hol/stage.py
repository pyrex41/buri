"""Construction hints for the proof builder. Never passed to ML as commands."""
import json
from pathlib import Path
from importer import alphabet, atoms, one, require
from deep import data
def stage(name,stem):
    entry,defs=one(stem.with_suffix('.ir'))
    symbols=set(atoms((entry,defs)))
    require(symbols<=alphabet.keys(),'unknown symbol')
    dest=Path('hol/build/'+name+'.raw')
    dest.write_text(data(entry)+'\n'+''.join(data(d)+'\n' for d in defs))
    print(name,len(defs))
if __name__=='__main__':
    info=json.loads(Path('hol/build/generator.json').read_text())
    Path('hol/build/paths').write_text(''.join(f'{n} {info["source"][n]} {len(ps)}\n' for n,ps,b in one(Path('out/online.core'))))
    stage('compiler',Path('out/system-compiler'))
    for path in sorted(Path('build').glob('*/out/member*.ir')):
        stage(path.parents[1].name+'_'+path.stem[-1],path)
    Path('hol/build/vocab').write_text(''.join(s+'\n' for s in alphabet))
