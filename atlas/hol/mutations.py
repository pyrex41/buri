"""Bypass proof/check.py on purpose. Only a HOL equation mismatch counts."""
from importer import embed,one,Path
from shutil import copyfile
from tempfile import TemporaryDirectory

_,ids,opts,deploy=one(Path("profiles/fast.shen"))
cfg=(1,ids[1:],1,opts,deploy)
src=one(Path('out/system.core'))
with TemporaryDirectory() as tmp:
    stem=Path(tmp)/'mut'
    for name,ext,before,after in [
        ('badEffect','kl','nova.perform','simple-error'),
        ('badCompare','kl','(< ','(= '),
        ('badPort','kl','18400','18401'),
        ('badFold','cert','(mark ((q ()) hole hole (q 1)))','(mark ((q ()) hole hole (q 42)))')]:
        for suffix in ['cert','kl']:
            p=stem.with_suffix('.'+suffix)
            copyfile('build/fast/out/member1.'+suffix,p)
            if suffix==ext:
                s=p.read_text()
                if before not in s: raise ValueError(name)
                p.write_text(s.replace(before,after,1))
        embed(src,cfg,stem,'sys.member1',Path('hol/build/'+name+'.data'))
