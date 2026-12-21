from importer import alphabet,paths,embed,atoms,one,Path
root=Path('hol/build')
out=Path('results/allocation/out')
drv=one(out/'online.core')
for sym in atoms(drv):
    alphabet.setdefault(sym,len(alphabet))
addr=paths([f for f,_,_ in drv])
(root/'apaths').write_text(''.join(f'{f} {addr[f]} {len(ps)}\n' for f,ps,_ in drv))
embed(drv,drv,out/'generator','nova.gen',root/'agen.data')
