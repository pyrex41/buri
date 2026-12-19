"""Count symbolic prim uses in a pinned capture, including nested code. No reachability claims."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'tests/shen-jit'))
from stage0_to_rocq import parse, tokens


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def scan(directory):
    lock = json.loads((ROOT/'ports/shen-jit/v021.lock.json').read_text())
    table = json.loads((ROOT/'migration/rv64-primitives.json').read_text())
    require(table['executable'] == lock['binary_sha256'], 'wrong ELF')
    by_name = {r['name']: r for r in table['records']}
    require(len(by_name) == len(table['records']), 'ambiguous primitive')
    files = {p.name: p.read_bytes() for ext in ('forms','sbc')
             for p in sorted(directory.glob('*.'+ext))}
    manifest = ''.join(f'{sha256(data).hexdigest()}  {name}\n' for name,data in files.items())
    require(sha256(manifest.encode()).hexdigest() == lock['stage0_manifest_sha256'],
            'stage0 capture drift')
    counts, uses, changes = Counter(), Counter(), Counter()

    def visit(tree, depth):
        tag,code = tree
        require(tag == 'list' and len(code) == (7 if depth else 8) and code[0] == ('atom','code')
                and code[5][0] == code[6][0] == 'list', 'unexpected code layout')
        counts['nested' if depth else 'defuns'] += 1
        for kind,ins in code[5][1]:
            require(kind == 'list' and ins and ins[0][0] == 'atom', 'invalid instruction')
            counts['instructions'] += 1
            if ins[0][1] == 'prim':
                require(len(ins) >= 3 and ins[2][0] == 'atom', 'invalid prim')
                row = by_name[ins[2][1]]
                require(row['arity'] == len(ins)-3, 'operand count mismatch '+row['name'])
                uses[row['name']] += 1
                changes[row['comparison']] += 1
        for child in code[6][1]:
            visit(child, depth+1)

    for name,data in files.items():
        if name.endswith('.sbc'):
            counts['files'] += 1
            for kind,form in parse(tokens(data.decode())):
                require(kind == 'list' and len(form) == 3 and form[0] == ('atom','defun'),
                        'unexpected top-level form')
                visit(form[2], 0)
    return dict(kind='symbolic_stage0_observation',proof='UNKNOWN',
                executable=table['executable'],manifest=lock['stage0_manifest_sha256'],
                counts=counts,prim_uses=sum(uses.values()),by_comparison=changes,
                by_name=dict(sorted(uses.items())))


if __name__ == '__main__':
    result = scan(Path(sys.argv[1]))
    encoded = json.dumps(result, indent=2)+'\n'
    if sys.argv[2:] == ['--check']:
        require(encoded == (ROOT/'migration/stage0-primitives.json').read_text(), 'inventory drift')
        print(result['prim_uses'], 'symbolic primitive calls. Execution UNKNOWN.')
    else:
        print(encoded,end='')
