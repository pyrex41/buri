"""Run Coq 8.19 inspection against retained read-only Part B objects."""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import re
import subprocess

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def request(row, *, islaris=False):
    module = row['module']
    namespaces = r'isla\.examples' if islaris else 'BuriArm'
    if not re.fullmatch('(' + namespaces + r'|isla\.instructions\.buri_chez_add)\.[A-Za-z0-9_]+', module):
        raise ValueError(module)
    lines = [f'Require Import {module}.', 'Set Printing All.', f'Print Module {module}.']
    seen = set()
    for line in row['declarations']:
        if not line.startswith(('prf ', 'def ', 'scheme ', 'ax ')):
            continue
        kind, span, prefix, name = line.split()
        if prefix != '<>' or not re.fullmatch(r"[A-Za-z_σ][A-Za-z0-9_']*", name) or name in seen:
            raise ValueError(line)
        seen.add(name)
        q = f'{module}.{name}'
        lines.extend([f'Check {q}.',f'Print Assumptions {q}.'])
        if kind == 'prf':
            lines.append(f'Print All Dependencies {q}.')
    if not seen:
        raise ValueError(module)
    return ('\n'.join(lines)+'\n').encode()

def snapshot(row, directory, *, islaris=False):
    """Verify a complete local query manifest against an arm-index observation."""
    name = row['module'].split('.')[-1]
    out = directory / name
    req, raw = out/'Inspect.v', out/'raw.log'
    if req.read_bytes() != request(row, islaris=islaris) or not raw.stat().st_size:
        raise ValueError('invalid query for '+name)
    hashes = [(row[key], name + suffix) for key,suffix in
              [('glob','.glob'),('source','.v'),('object','.vo')]]
    hashes.extend([(digest(req),req.name),(digest(raw),raw.name)])
    if (out/'SHA256SUMS').read_text().splitlines() != [h+'  '+p for h,p in hashes]:
        raise ValueError('manifest mismatch for '+name)
    return dict(request=hashes[3][0], output=hashes[4][0])


def capture(row):
    mod = row['module']
    name = mod.split('.')[-1]
    req_bytes = request(row, islaris=args.islaris)
    subdir = 'examples' if args.islaris else 'buri'
    if mod.startswith('isla.instructions.'):
        subdir = 'instructions/buri_chez_add'
    base = args.work / subdir / name
    inputs = [base.with_suffix(s) for s in ('.glob','.v','.vo')]
    hashes = [row[k] for k in ('glob','source','object')]
    if list(map(digest,inputs)) != hashes:
        raise ValueError(mod)
    out = args.output / name
    out.mkdir(exist_ok=True)
    req = out/'Inspect.v'
    raw = out/'raw.log'
    manifest = out/'SHA256SUMS'
    manifest.unlink(missing_ok=True)
    req.write_bytes(req_bytes)
    command = ['docker','run','--rm','--platform','linux/amd64','--network','none','--read-only',
               '--tmpfs','/tmp:size=128m','--memory=7g','--cpus=2',
               '-v',f'{args.work.resolve()}:/b:ro','-v',f'{req.resolve()}:/Inspect.v:ro',
               '-e',f'ARM819_ENV={args.env}',args.image,'sh','-ec','''
export COQPATH="$ARM819_ENV/lib/coq/8.19/user-contrib"
cd /tmp
cp /Inspect.v .
ulimit -v 7340032
ulimit -f 524288
exec timeout 300 "$ARM819_ENV/bin/coqc" "$@" Inspect.v
''','sh']
    if args.islaris:
        command += ['-Q','/b/instructions','isla.instructions','-Q','/b/examples','isla.examples','-Q','/b/repr','Buri']
    else:
        contrib = args.env + '/lib/coq/8.19/user-contrib'
        command += ['-Q',contrib+'/SailStdpp','SailStdpp','-R',contrib+'/SailArm','SailArm',
                    '-Q','/b/instructions','isla.instructions','-Q','/b/buri','BuriArm']
    with raw.open('wb') as stdout, (out/'stderr.log').open('wb') as stderr:
        rc = subprocess.run(command, stdout=stdout, stderr=stderr,timeout=330).returncode
    if rc or not raw.stat().st_size:
        print('FAILED',mod,rc,flush=True)
        return False
    if list(map(digest,inputs)) != hashes or req.read_bytes() != req_bytes:
        raise ValueError(mod)
    manifest.write_text(''.join(f'{digest(p)}  {p.name}\n' for p in inputs+[req,raw]))
    print('Captured',mod,raw.stat().st_size,flush=True)
    return True

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    for key in ('work','output','index'):
        ap.add_argument(key,type=Path)
    ap.add_argument('--env',required=True)
    ap.add_argument('--image',required=True)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--islaris',action='store_true')
    ap.add_argument('--only',nargs='+')
    args = ap.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    rows = list(map(json.loads,args.index.read_text().splitlines()))
    if args.only:
        rows = [r for r in rows if r['module'].split('.')[-1] in args.only]
    if not rows:
        raise SystemExit('no modules')
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        ok = list(pool.map(capture,rows))
    raise SystemExit(0 if all(ok) else 1)
