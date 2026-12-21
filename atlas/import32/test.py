"""Check import sensitivity and the symbol/driver ABI before replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys
sys.path.insert(0,'hol')
from importer import alphabet,one,paths
for name,i in dict(shape=86,q=8,hole=9,main=2).items():
    if alphabet[name]!=i: raise SystemExit('symbol drift '+name)
program=one(Path('results/allocation/out/online.core'))
indexes=paths(range(len(program)))
for name,path in [('select','[F;F;F;T;T;F]'),('collect','[F;F;T;F;F]')]:
    [entry]=[indexes[i] for i,(f,params,_) in enumerate(program) if f==name and len(params)==3]
    if entry!=path: raise SystemExit('external call drift '+name)
print('PASS symbol and external call ABI')
src=Path('check32/check.shen').read_text()
expected=Path('import32/source.sml').read_bytes()
cases=[
 ('hole -> true','hole -> false'),
 ('(cc.pattern B)','(cc.pattern A)'),
 ('(cc.pats Ns Ps)','(cc.pats Ps Ns)'),
 ('(cc.key P K)','(cc.key K P)'),
 ('(< (length H) (length P))','(< (length P) (length H))'),
 ('(cc.collect Y [] [])','(cc.collect Y Y [])'),
 ('(element? K Keys)','(element? Keys K)'),
 ('[K V Y C]','[K V Y Y]'),
 ('[[K H] | Ws]','[[J H] | Ws]'),
 ('(= H [])','(= H H)'),
 ('(not (element? K Ks))','(element? K Ks)'),
 ('(cc.distinct Keys)','true'),
 ('(cc.select P K','(cc.select K P'),
 ('[main [[q S] hole]]','[main [[q S] S]]')]
with TemporaryDirectory() as tmp:
    p=Path(tmp)/'variant.shen'
    for a,b in cases:
        if a not in src: raise SystemExit('missing mutation '+a)
        p.write_text(src.replace(a,b,1))
        result=subprocess.run([sys.executable,'import32/import.py',p],capture_output=True,check=True)
        if result.stdout==expected: raise SystemExit('missed mutation '+a)
print('PASS',len(cases),'source mutations changed the generated equations')
