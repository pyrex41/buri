"""Emit only first-order data. The HOL scripts check all derivations."""
from importer import alphabet,paths,embed,atoms,one,Path
root=Path('hol/build')
out=root/'evidence/out'
drv=one(out/'online.core')
sys=one(Path('out/system.core'))
for sym in atoms(drv): alphabet.setdefault(sym,len(alphabet))
addr=paths([f for f,_,_ in drv])
(root/'wpaths').write_text(''.join(f'{f} {addr[f]} {len(ps)}\n' for f,ps,_ in drv))
(root/'wsymbols').write_text(''.join(f'{k} {v}\n' for k,v in alphabet.items()))
embed(drv,drv,out/'generator','nova.gen',root/'wgen.data')
embed(drv,sys,out/'system-compiler','sys.compiler',root/'wcomp.data')
_,ids,opts,dep=one(Path('profiles/fast.shen'))
for i in ids:
    cfg=(i,tuple(j for j in ids if i!=j),len(ids)//2,opts,dep)
    embed(sys,cfg,out/f'member{i}',f'sys.member{i}',root/f'w{i}.data')
for name in ('compat','hosts','five','seven'):
    _,ids,opts,dep=one(Path('profiles')/(name+'.shen'))
    for i in ids:
        cfg=(i,tuple(j for j in ids if j!=i),len(ids)//2,opts,dep)
        embed(sys,cfg,out.parent/name/f'member{i}',f'sys.member{i}',root/f'profile_{name}{i}.data')
