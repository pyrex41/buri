"""Encode the parsed driver using the vocabulary of the shallow embedding."""
from importer import alphabet,atoms,one,Path
drv=one(Path('results/allocation/out/online.core'))
for sym in atoms(drv): alphabet.setdefault(sym,len(alphabet))
def datum(x):
    if isinstance(x,tuple): return '(enc ['+';'.join(map(datum,x))+'])'
    if type(x)==int:return '(Num '+str(x).replace('-','~')+')'
    return '(Sym '+str(alphabet[x])+')'
for name,params,e in drv:
    print('(%d,[%s],%s)'%(alphabet[name],';'.join(str(alphabet[p]) for p in params),datum(e)))
