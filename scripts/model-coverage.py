"""Compare recorded HOL4 conclusions without running the kernel."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = '13ea33266de7e1c2c83d4f0f662ea83675fe92d0'
DIGEST = '707c3fa7ab73d9cd0f1768b334b10caa8525a0a392b04f45b66c77e455667385'
ORIGINAL = [
    "Entry021.alternate",
    "Entry021.arith_add",
    "Entry021.arith_sub",
    "Entry021.arity_exit",
    "Entry021.foreign",
    "Entry021.format8_bytes",
    "Entry021.format8_injective",
    "Entry021.function_add",
    "Entry021.function_sub",
    "Entry021.inline_alloc_failure",
    "Entry021.inline_other_cell",
    "Entry021.inline_restore_twice",
    "Entry021.mutable_current",
    "Entry021.ordinary",
    "Entry021.ordinary_witness",
    "Entry021.other_header",
    "Entry021.other_tag",
    "Entry021.path_witness",
    "Entry021.register_materialization",
    "Entry021.sealed_late_bind",
    "Entry021.sealed_missing",
    "Entry021.sealed_stable",
    "Entry021.zero_count"
]


def read(name):
    return json.loads((ROOT/'migration'/name).read_bytes())


def coverage(model, replay):
    goals = model['release_goals']
    checked = replay['checked']
    original = {k: goals.get(k) for k in ORIGINAL}
    if hashlib.sha256(json.dumps(original, sort_keys=True).encode()).hexdigest() != DIGEST:
        raise ValueError('historical statement drift')
    if (model['revision'] != replay['revision'] or replay['scope'] != 'local HOL4 model replay'
            or not checked.items() <= goals.items()
            or sorted(replay['pending']) != sorted(goals.keys() - checked.keys())):
        raise ValueError('inconsistent model replay record')
    for path, digest in replay['inputs'].items():
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest() != digest:
            raise ValueError('stale replay input ' + path)
    return dict(baseline=BASE, original_registered=len(original),
                original_checked=len(original.keys() & checked.keys()),
                model_registered=len(goals), model_checked=len(checked),
                implementation=replay['implementation'])


if __name__ == '__main__':
    print(json.dumps(coverage(read('entry-v021.json'), read('production-replay.json'))))
