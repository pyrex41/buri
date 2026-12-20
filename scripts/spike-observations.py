"""Emit source-matched observations for the archived image measurement and decoder probe."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def collect(root,work,name):
    probe = name == 'BuriDecodeProbe'
    base=work/('probe' if probe else 'image')/name
    path=('ports/arm/coq/' if probe else 'spikes/image-decode/')+name+'.v'
    module=('BuriArm.' if probe else 'Buri.')+name
    sources={r['path']:r['sha256'] for r in json.loads((root/'migration/sources.json').read_text())['files']}
    source=base.with_suffix('.v')
    obj=base.with_suffix('.vo')
    glob=base.with_suffix('.glob')
    lines=glob.read_text().splitlines()
    if (digest(source)!=sources[path] or digest(root/path)!=sources[path] or not obj.stat().st_size
        or lines[1]!='F'+module):
        raise ValueError(path)
    decl=[x for x in lines[2:] if not x.startswith(('R','binder '))]
    if probe:
        # Coq's glob records a proof start even though Abort discards it.
        if decl!=['def 1025:1038 <> chez_word_0014','prf 1914:1938 <> chez_0014_decodes_to_adds']:
            raise ValueError(decl)
        decl=decl[:1]
    return dict(path=path,source=sources[path],state='object observed',module=module,
                declarations=decl,object=digest(obj),glob=digest(glob),queries=[],
                referenced_modules=sorted({x.split()[1] for x in lines[2:] if x.startswith('R')}))

def request(row):
    module=row['module']
    lines=[f'Require Import {module}.','Set Printing All.',f'Print Module {module}.']
    for d in row['declarations']:
        if d.startswith('mod '): continue
        kind,span,scope,name=d.split()
        if kind not in ('def','rec') or scope!='<>' or not re.fullmatch('[a-zA-Z0-9_]+',name):
            raise ValueError(d)
        lines.extend([f'Check {module}.{name}.',f'Print Assumptions {module}.{name}.'])
    if module=='BuriArm.BuriDecodeProbe':
        lines.append('Fail Check BuriArm.BuriDecodeProbe.chez_0014_decodes_to_adds.')
    return ('\n'.join(lines)+'\n').encode()

def bound(root, work, name):
    row = collect(root, work, name)
    out = work / 'probe' if name == 'BuriDecodeProbe' else work / 'queries' / name
    req, log = out / 'Inspect.v', out / 'raw.log'
    if req.read_bytes() != request(row) or not log.stat().st_size:
        raise ValueError(name)
    row['queries'] = [dict(request=digest(req), output=digest(log))]
    folder = 'probe' if name == 'BuriDecodeProbe' else 'image'
    items = [(row[field], f'{folder}/{name}.{ext}') for field, ext in
             [('source','v'), ('object','vo'), ('glob','glob')]]
    items.extend((digest(path), path.relative_to(work)) for path in (req, log))
    if (out / 'SHA256SUMS').read_text().splitlines() != [f'{h}  {p}' for h,p in items]:
        raise ValueError('query manifest mismatch: ' + name)
    return row


def check_image(root, work, deps):
    exe = work / 'output/shen-jit'
    if digest(exe) != 'e0acd5132a9d876e7618bf1f400706abd82330d18458d209ee064d81d3c10c8d':
        raise ValueError('unexpected v0.6 executable')
    stage = work / 'src/build/stage0'
    listing = ''.join(f'{digest(p)}  {p.name}\n' for ext in ('forms','sbc')
                      for p in sorted(stage.glob('*.' + ext)))
    if hashlib.sha256(listing.encode()).hexdigest() != 'ec9b387204471bfce36162019601b89493eb29abc4e42e8b8424d0ab903ab736':
        raise ValueError('unexpected Stage 0')
    with tempfile.TemporaryDirectory(dir=work) as td:
        source = Path(td) / 'ImgData.v'
        subprocess.run([sys.executable, '-B', root / 'spikes/image-decode/image_to_rocq.py',
                        'output/shen-jit', 'src/build/stage0', source],
                       cwd=work, check=True, timeout=60)
        if source.read_bytes() != (work / 'image/ImgData.v').read_bytes():
            raise ValueError('generated ImgData.v mismatch')
    pinned = {r['module']: r for r in map(json.loads, (root / 'migration/jit-818.jsonl').read_text().splitlines()) if 'module' in r}
    for name in ('JitImage', 'JitBytecode', 'JitLowerStage0'):
        for ext, key in (('v','source'), ('vo','object'), ('glob','glob')):
            if digest(deps / (name + '.' + ext)) != pinned['Buri.' + name][key]:
                raise ValueError('unexpected dependency ' + name + '.' + ext)
    for ext, expected in (
        ('v','7a88e0cf1994bad39c4012c48359c56f6d65f15dfd632d8f36794df6bb68bc3e'),
        ('glob','8f8988186d7d63e12fb1ff5f3a6e9010277ca3b8124808fe009b9edf795596c9'),
        ('vo','8a60e0ba7fc40108b8ab8fb322f4a474c55e367bf5dafa243b7dc97dbccc7983')):
        if digest(work / ('image/ImgData.' + ext)) != expected:
            raise ValueError('unexpected ImgData.' + ext)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('lane', choices=['image','probe'])
    parser.add_argument('work', type=Path)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--deps', type=Path)
    args = parser.parse_args()
    root, work = args.root.resolve(), args.work.resolve()
    if args.lane == 'image':
        if not args.deps:
            parser.error('image requires --deps with the retained Coq 8.18 dependency directory')
        check_image(root, work, args.deps)
        names = ['ImgRun','ImgSum','ImgMut']
    else:
        names = ['BuriDecodeProbe']
    rows = [bound(root, work, name) for name in names]
    for row in rows:
        print(json.dumps(row, sort_keys=True, separators=(',',':')))
