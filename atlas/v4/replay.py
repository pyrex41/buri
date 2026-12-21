from pathlib import Path
from shutil import copy
from tempfile import TemporaryDirectory
import sys
root=Path(__file__).resolve().parents[1]
sys.path[1:1]=[str(root/d) for d in ('proof','witness','allocation')]
from check import one,validate
out=Path('out')
online=one(out/'online.core')
system=one(out/'system.core')
def check(src,v,stem,entry):
    validate(src,v,stem,entry,evidence=True,allocation=4)
check(online,online,out/'generator','nova.gen')
check(online,system,out/'system-compiler','sys.compiler')
for profile in ('fast','compat','hosts','five','seven'):
    _,ids,options,deploy=one(root/f'profiles/{profile}.shen')
    for i in ids:
        cfg=i,tuple(j for j in ids if j!=i),len(ids)//2,options,deploy
        check(system,cfg,(out if profile=='fast' else Path(profile))/f'member{i}',f'sys.member{i}')
for name in ('free','dead','split','pool','twins','recur','collide'):
    src=one(out/f'{name}.core')
    check(online,src,out/f'{name}-compiler',name+'.comp')
    check(src,40 if name=='recur' else 'true' if name in ('free','dead') else 'false',out/name,name+'.dst')
with TemporaryDirectory() as d:
    stem=Path(d)/'free'
    for ext in ('.kl','.shen','.proof','.ir','.cert'):
        copy(out/('free'+ext),stem.with_suffix(ext))
    for ext,old,new in (('.ir','fresh','shared'),('.ir','(0 main)','(main)'),('.proof','fresh','shared'),('.ir','closure','lambda')):
        p=stem.with_suffix(ext)
        before=p.read_text()
        if old not in before:
            raise ValueError('invalid test')
        p.write_text(before.replace(old,new,1))
        try:
            check(one(out/'free.core'),'true',stem,'free.dst')
        except ValueError as e:
            print('REJECT',ext,old,new,e)
        else:
            raise ValueError('accepted changed allocation')
        p.write_text(before)
