"""Reproduce elaborated Rocq induction signatures. No proof judgments."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'migration/scheme-types'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def modules():
    groups = {}
    for key, entry in json.loads((ROOT/'migration/proof-definitions.json').read_text()).items():
        # Preserve source signatures after a translation moves to review.
        if entry['kind'] in ('Scheme', 'Combined Scheme') and key.split('.')[0] in (
                'JitLowerKont', 'JitEmitKont', 'JitFrontD', 'ContractLogic'):
            if not re.fullmatch(r"[a-zA-Z][\w']*(?:\.[a-zA-Z][\w']*)+", key, re.ASCII):
                raise ValueError(key)
            module = key.split('.')[0]
            if entry['source'] != f'rocq/{module}.v':
                raise ValueError(key)
            groups.setdefault(module, []).append(key)
    for lane in ('core', 'jit'):
        for row in map(json.loads, (ROOT/f'migration/{lane}-818.jsonl').read_text().splitlines()):
            name = row.get('module', '').removeprefix('Buri.')
            if name in groups and 'object' in row:
                if row['path'] != f'rocq/{name}.v' or sha((ROOT/row['path']).read_bytes()) != row['source']:
                    raise ValueError('source drift '+name)
                yield name, row, groups.pop(name)
    if groups:
        raise ValueError('missing objects '+str(list(groups)))


def query(name, keys):
    return (f'From Buri Require Import {name}.\nSet Printing All.\n'
            'Set Printing Width 132.\nSet Printing Depth 100000.\n' +
            ''.join(f'Check Buri.{key}.\nPrint Assumptions Buri.{key}.\n' for key in keys)).encode()


def capture(name, row, script):
    obj = ROOT/'_build/rocq'/(name+'.vo')
    if sha(obj.read_bytes()) != row['object']:
        raise ValueError('object drift '+name)
    with tempfile.TemporaryDirectory(dir=ROOT/'_build') as temp:
        src = Path(temp)/'SchemeTypes.v'
        src.write_bytes(script)
        return subprocess.run([ROOT/'scripts/rocq', 'coqc', '-Q', '_build/rocq', 'Buri', src],
                              cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=300).stdout


def check(replay=False, write=False):
    records = {}
    for name, row, keys in modules():
        script = query(name, keys)
        dest = OUT/(name+'.txt')
        data = capture(name, row, script) if replay or write else dest.read_bytes()
        if not data or b'...' in data or len(data) > 8_000_000:
            raise ValueError('empty, truncated or oversized capture '+name)
        # A missing/reordered Check or unexpected assumption inventory must
        # trigger review even during regeneration.
        headings = [line for line in data.decode().splitlines() if line and not line[0].isspace()]
        expected = [line for key in keys for line in
                    (key.split('.', 1)[1], 'Closed under the global context')]
        if headings != expected:
            raise ValueError('changed signature order or assumptions '+name)
        if write:
            OUT.mkdir(exist_ok=True)
            dest.write_bytes(data)
        elif data != dest.read_bytes():
            raise ValueError('replay drift '+name)
        records[name] = dict(goals=keys, source=row['source'], object=row['object'],
                             query=sha(script), output=sha(data))
    manifest = OUT/'index.json'
    if write:
        manifest.write_text(json.dumps(records, indent=2, sort_keys=True)+'\n')
    elif records != json.loads(manifest.read_text()):
        raise ValueError('scheme signature manifest drift')
    return records


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--replay', action='store_true')
    mode.add_argument('--write', action='store_true')
    args = parser.parse_args()
    records = check(args.replay, args.write)
    print(sum(len(row['goals']) for row in records.values()), 'historical signatures. HOL4 parity UNKNOWN.')
