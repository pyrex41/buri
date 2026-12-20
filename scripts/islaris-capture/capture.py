"""Capture historical Islaris observations or verify a retained capture."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from arm_queries import digest, snapshot

IMAGE = 'sha256:22b97492bf85408e99acab7fb793bc63cfbf461b848c29658be6a4d82c504626'
ENV = '/nix/store/rf3b7wqjlbd2jv7wiqf19v863ab34fgc-islaris-sail-env'
LANES = {'default': 'buri_chez_add', 'e9b5d945': 'buri_chez_add-isla-e9b5d945'}
TRACES = 'a0 a4 a8 ac a10 a14 a18 a1c a20 instrs'.split()


def files(variant):
    for subdir, names, prefix, origin in (
        ('repr', ['ChezLayout', 'ChezWord'], 'Buri.', 'rocq'),
        ('instructions/buri_chez_add', TRACES, 'isla.instructions.buri_chez_add.',
         'ports/arm/islaris/instructions/' + variant),
        ('examples', ['buri_chez_add', 'buri_chez_add_shen'], 'isla.examples.', 'ports/arm/islaris')):
        for name in names:
            yield origin + '/' + name + '.v', Path(subdir) / name, prefix + name


def build(work, sources):
    driver = (ROOT / 'ports/arm/islaris/check-islaris-shen.sh').read_text()
    compile_commands = driver[driver.index('\nQ=('):]
    for variant in LANES.values():
        directory = work / variant
        for path, base, _ in files(variant):
            dest = directory / base.with_suffix('.v')
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, dest)
            if digest(dest) != sources[path]:
                raise ValueError(path)
        with (directory / 'build.log').open('wb') as log:
            subprocess.run(['docker', 'run', '--rm', '-i', '--network', 'none',
                            '--platform', 'linux/amd64', '--cpus=2', '--memory=7g',
                            '-v', f'{directory}:/work', '-e', f'ARM819_ENV={ENV}', IMAGE,
                            'sh', '-lc', 'cd /work && timeout 805 bash -ex -o pipefail'],
                           input=('export PATH="$ARM819_ENV/bin:$PATH" COQPATH="$ARM819_ENV/lib/coq/8.19/user-contrib"\n'
                                  "coqc --version | grep 'version 8.19.0'\n" +
                                  compile_commands).encode(),
                           stdout=log, stderr=subprocess.STDOUT, check=True, timeout=840)


def observe(work, variant, sources):
    for path, base, module in files(variant):
        base = work / variant / base
        glob, obj = base.with_suffix('.glob'), base.with_suffix('.vo')
        lines = glob.read_text().splitlines()
        if (digest(ROOT / path) != sources[path] or digest(base.with_suffix('.v')) != sources[path]
                or lines[1] != 'F' + module or not obj.stat().st_size):
            raise ValueError(path)
        if module.startswith('isla.'):
            yield dict(audit=None, path=path, source=sources[path], state='object observed',
                       object=digest(obj), glob=digest(glob), module=module, queries=[],
                       declarations=[x for x in lines[2:] if not x.startswith(('R', 'binder '))],
                       referenced_modules=sorted({x.split()[1] for x in lines[2:] if x.startswith('R')}))


def encode(rows):
    return ''.join(json.dumps(r, sort_keys=True, separators=(',', ':')) + '\n' for r in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebind', type=Path, help='verify retained objects and queries without Docker')
    parser.add_argument('--parent', type=Path, help='parent of fresh retained staging directory')
    args = parser.parse_args()
    sources = {r['path']: r['sha256'] for r in
               json.loads((ROOT / 'migration/sources.json').read_text())['files']}
    arm = {r['path']: r for r in map(json.loads, (ROOT / 'migration/arm-819.jsonl').read_text().splitlines())}
    if args.rebind:
        work = args.rebind.resolve()
    else:
        work = Path(tempfile.mkdtemp(prefix='islaris-', dir=args.parent)).resolve()
        print('Retained staging directory', work, file=sys.stderr, flush=True)
        build(work, sources)

    added = []
    for lane, variant in LANES.items():
        rows = list(observe(work, variant, sources))
        queries = work / 'queries' / lane
        if not args.rebind:
            index = work / (lane + '.jsonl')
            index.write_text(encode(rows))
            subprocess.run([sys.executable, '-B', ROOT / 'scripts/arm_queries.py',
                            work / variant, queries, index, '--image', IMAGE, '--env', ENV,
                            '--islaris', '--jobs', '2'], stdout=sys.stderr, check=True)
        for row in rows:
            row['queries'] = [snapshot(row, queries, islaris=True)]
            if lane == 'default' and row['path'] in arm:
                previous = arm[row['path']]
                if any(row[k] != previous[k] for k in ('source', 'glob', 'object', 'module')):
                    raise ValueError('ARM overlap mismatch ' + row['path'])
            elif lane == 'default' or '/instructions/' in row['path']:
                added.append(row)
    if len(added) != 14 or len({r['path'] for r in added}) != 14:
        raise ValueError('expected eight overlaps and fourteen distinct new paths')
    sys.stdout.write(encode(added))


if __name__ == '__main__':
    main()
