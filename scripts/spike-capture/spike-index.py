"""Package retained BuriArm spike objects and optional raw query fingerprints."""
import argparse
import json
from pathlib import Path
import runpy
import sys

modules = ['BuriJitWords','BuriJitModels','BuriJitMem','Probe']
dependencies = ['BuriArmAdds','BuriArmDecode','BuriArmSeq','BuriArmFastPath']

def capture(root,work,queries):
    lib = runpy.run_path(str(root / 'scripts/arm-index.py'))
    digest, audit = lib['digest'], lib['audit']
    sys.path.insert(0,str(root / 'scripts'))
    from arm_queries import snapshot
    sources = {r['path']:r['sha256'] for r in
               json.loads((root/'migration/sources.json').read_text())['files']}
    deps = {r['module']:r['object'] for r in map(json.loads,
            (root/'migration/arm-819.jsonl').read_text().splitlines())}
    for name in dependencies:
        if digest(work/'buri'/(name+'.vo')) != deps['BuriArm.'+name]:
            raise ValueError('dependency mismatch: '+name)
    for name in modules:
        path = 'spikes/jit-in-model-aarch64/coq/'+name+'.v'
        module = 'BuriArm.'+name
        base = work/'buri'/name
        src,glob,obj = (base.with_suffix(ext) for ext in ('.v','.glob','.vo'))
        lines = glob.read_text().splitlines()
        if (digest(root/path) != sources[path] or digest(src) != sources[path]
                or lines[1] != 'F'+module or not obj.stat().st_size
                or (work/(name+'.status')).read_text().strip() != '0'):
            raise ValueError(path)
        evidence = None if name == 'Probe' else audit(src,work/(name+'.log'))
        row = dict(audit=evidence,path=path,source=sources[path],state='object observed',
                   object=digest(obj),glob=digest(glob),module=module,queries=[],
                   declarations=[x for x in lines[2:] if not x.startswith(('R','binder '))],
                   referenced_modules=sorted({x.split()[1] for x in lines[2:] if x.startswith('R')}))
        if queries:
            row['queries'] = [snapshot(row,queries)]
        yield row

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    parser.add_argument('--queries', type=Path)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    for row in list(capture(args.root,args.work,args.queries)):
        print(json.dumps(row,sort_keys=True,separators=(',',':')))
