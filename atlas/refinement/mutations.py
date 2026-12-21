"""Compile disposable broken backends and require rejection by the real suite."""
from pathlib import Path
import subprocess,tempfile,shutil
root=Path(__file__).resolve().parents[1]
cases=[
 ('no-sync','storage.hrl','ok=file:sync(F).\nclose_store(F)','ok.\nclose_store(F)','expected_eio'),
 ('trailing','atlas_effects.erl','Size =:= Used', 'Size >= Used','accepted'),
 ('wrong-prefix','transport.hrl','false -> maps:get(J,M,0)','false -> max(0,maps:get(J,M,0)-1)','badmatch'),
 ('unbounded','atlas_effects.erl','N<32','N<64','badmatch')]
for label,name,old,new,why in cases:
    with tempfile.TemporaryDirectory() as d:
        work=Path(d)
        shutil.copytree(root/'refinement',work/'refinement')
        shutil.copytree(root/'system',work/'system')
        shutil.copytree(root/'build/fast',work/'build/fast')
        for folder in ('system','build/fast'):
            file=work/folder/name
            code=file.read_text()
            assert code.count(old)==1
            file.write_text(code.replace(old,new))
        r=subprocess.run([work/'refinement/run'],cwd=work,text=True,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,timeout=45)
        if not r.returncode or why not in r.stdout: raise RuntimeError((label,r.stdout[-900:]))
        print('REJECT',label,why,flush=True)
