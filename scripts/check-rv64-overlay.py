"""Reconstruct the RV64 build's selected source inputs, without compiling them."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
lock = json.loads((root/'ports/shen-jit/v021.lock.json').read_bytes())
record = json.loads((root/'migration/rv64-overlay.json').read_bytes())
if len(sys.argv) != 2:
    sys.exit('usage: check-rv64-overlay.py SHEN_JIT_REPO')
if record['revision'] != lock['commit'] or record['binary_sha256'] != lock['binary_sha256']:
    sys.exit('RV64 overlay release drift')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    data = (root/'ports/shen-jit'/name).read_bytes()
    if record['inputs'][name] != digest(data):
        sys.exit('overlay input drift '+name)
    return data


with tempfile.TemporaryDirectory(prefix='rv64-overlay-') as tmp:
    work = Path(tmp)
    runtime = work/'src/runtime'
    runtime.mkdir(parents=True)
    read('v021/build-rv64.sh')
    for name in ('src/runtime/jit.c','src/runtime/heap.c'):
        data = subprocess.check_output(['git','-C',sys.argv[1],'cat-file','blob',
                                        lock['commit']+':'+name],timeout=20)
        if digest(data) != record['original'][name]:
            sys.exit('source mismatch '+name)
        (work/name).write_bytes(data)

    def apply(file, *paths):
        subprocess.run(['git','apply','--no-index',*('--include='+p for p in paths)],
                       cwd=work,input=read(file),check=True,timeout=15)

    apply('shen-jit-rv64-arena.patch','local.mk','spikes-overlay/*','src/runtime/jit.c')
    heap = runtime/'heap.c'
    guard = b'#ifdef MADV_HUGEPAGE\n'
    if heap.read_bytes().count(guard) != 1:
        sys.exit('unexpected heap guard')
    heap.write_bytes(heap.read_bytes().replace(guard,
                     b'#if defined(MADV_HUGEPAGE) && !defined(SPIKE_NO_THP)\n'))
    apply('v021/scalar.patch','src/runtime/jit.c')
    apply('v021/tls.patch','spikes-overlay/arena.lds')
    (runtime/'scalar-vector.h').write_bytes(read('v021/scalar-vector.h'))
    actual = {str(p.relative_to(work)):digest(p.read_bytes())
              for p in work.rglob('*') if p.is_file()}
    if actual != record['retained']:
        sys.exit('RV64 overlay mismatch')
    print(len(actual), 'RV64 source inputs match retained files. Compiler correspondence UNKNOWN.')
