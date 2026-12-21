import sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'proof'))
from check import validate,one
out=Path('out')
online=one(out/'online.core')
system=one(out/'system.core')
validate(online,online,out/'generator','nova.gen',True)
validate(online,system,out/'system-compiler','sys.compiler',True)
from tempfile import TemporaryDirectory
from shutil import copy
for profile in ('fast','compat','hosts','five','seven'):
    _,ids,options,deploy=one(root/f'profiles/{profile}.shen')
    for i in ids:
        cfg=i,tuple(j for j in ids if j!=i),len(ids)//2,options,deploy
        stem=(out if profile=='fast' else Path(profile))/f'member{i}'
        validate(system,cfg,stem,f'sys.member{i}',True)
for name,static in [('site','false'),('depth','true'),('split','false')]:
    code=one(out/f'{name}.core')
    validate(online,code,out/f'{name}-compiler',name+'.comp',True)
    validate(code,static,out/name,name+'.dst',True)
with TemporaryDirectory() as tmp:
    stem=Path(tmp)/'site'
    for ext in ('.cert','.ir','.kl','.shen'):
        copy((out/'site').with_suffix(ext),stem.with_suffix(ext))
    source=one(out/'site.core')
    text=(out/'site.proof').read_text()
    for old,new in [('(2 main)','(1 main)'),('no lookup','yes lookup'),
                    ('atlas-v2','atlas-v1'),('(no lookup (origin (2 main) lookup))','')]:
        if old not in text:
            raise ValueError("mutation no longer applicable")
        stem.with_suffix('.proof').write_text(text.replace(old,new))
        try:
            validate(source,'false',stem,'site.dst',True)
        except ValueError as exc:
            print("REJECT",old,exc)
        else:
            raise ValueError("invalid witness accepted")
