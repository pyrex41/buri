"""Sample the locked guest via QEMU's isolated debug stub. No proof judgments."""
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parents[1]
# PC to base register and displacement for the observed loads. HOL4 checks
# each address independently by decoding the corresponding instruction.
LOADS = {
    '13b11a': (8, 16), '13b128': (10, -5), '13b140': (10, 11),
    '13b144': (11, 15), '13b15a': (8, 0), '13b164': (8, 0),
    '13d83c': (8, 24), '13d868': (8, 0), '13df6c': (8, 24),
    '13df98': (8, 0),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def request(proc, command):
    payload = command.encode()
    proc.stdin.write(b'$' + payload + b'#%02x' % (sum(payload) % 256))
    proc.stdin.flush()
    require(proc.stdout.read(2) == b'+$', 'missing reply to ' + command)
    data = bytearray()
    while (byte := proc.stdout.read(1)) != b'#':
        require(byte and len(data) < 4096, 'invalid reply')
        data.extend(byte)
    require(int(proc.stdout.read(2), 16) == sum(data) % 256, 'checksum mismatch')
    proc.stdin.write(b'+')
    proc.stdin.flush()
    return data.decode('ascii')


def sample(proc, extended, slow=False, primitive=False):
    def ask(command):
        return request(proc, command)

    def stopped(command):
        require(ask(command).startswith(('T05', 'S05')), 'expected trap')

    def read(address, size):
        value = ask(f'm{address},{size:x}')
        require(re.fullmatch('[0-9a-f]{%d}' % (size * 2), value), 'memory read failed')
        return value

    def rows(name):
        with (ROOT/'migration'/name).open() as source:
            return list(csv.DictReader(source, delimiter='\t'))

    steps = rows('rv64-entry.tsv')
    exits = rows('rv64-exits.tsv')
    stopped('?')
    for pc in ('13b110', '13d830', '13df60'):
        require(ask('Z0,' + pc + ',2') == 'OK', 'breakpoint failed')
    result = ['pc\tbytes\taddress\tdata']
    blocks = ['entry\tstep\tpc\tbytes']
    continuations = ['entry\tstep\tpc\tx8\tx18\tframe\tcontinuation']
    handlers = ['entry\tstep\tpc\tx9\tprogram\tjit\tprimitive\tstub\treturn_bytes']
    pointers = ['entry\tstep\tpc\tx9\tprogram\tjit\tarity\tstub']
    def pointer(a):
        return int.from_bytes(bytes.fromhex(read(f'{a:x}', 8)), 'little')

    for count in (19, 22, 9, 18, 18):
        stopped('c')
        start = steps[0]['pc']
        first = None
        for i, row in enumerate(steps[:count] + [exits.pop(0)]):
            regs = bytes.fromhex(ask('g'))
            require(len(regs) >= 264, 'short register file')

            def reg(index):
                return int.from_bytes(regs[index*8:index*8+8], 'little')

            pc = f'{reg(32):x}'
            require(pc == row['pc'], 'different PC ' + pc)
            for key in row:
                if key.startswith('x'):
                    require(reg(int(key[1:])) == int(row[key], 16), 'different ' + key)
            ins = read(pc, len(row['bytes']) // 2)
            require(ins == row['bytes'], 'different code at ' + pc)
            if extended and count == 18:
                # Offsets from the locked ELF's DWARF, see dispatch.md.
                vm = reg(9)
                program = pointer(vm + 0x130)
                jit = pointer(program + 0xf0)
                arity = pointer(jit + 0x10)
                stub = read(f'{arity:x}', 24)
                pointers.append('\t'.join((start, str(i), pc, f'{vm:x}', f'{program:x}',
                                           f'{jit:x}', f'{arity:x}', stub)))
                block = read(start, 62)
                if slow:
                    # Observe the bytes following the guard, including
                    # the slow dispatch transfer. No claim of execution.
                    tail = read(f'{int(start, 16) + 62:x}', 192)
                    if primitive:
                        target = pointer(jit + 0x20)
                        handlers.append('\t'.join((start, str(i), pc, f'{vm:x}', f'{program:x}',
                                                  f'{jit:x}', f'{target:x}', read(f'{target:x}', 22),
                                                  read(f'{int(start, 16) + 254:x}', 8))))
                    fp = f'{reg(8):x}'
                    continuations.append('\t'.join((start, str(i), pc, fp,
                                                    f'{reg(18):x}', read(fp, 32), tail)))
                if first is None:
                    first = block
                require(first == block, 'arithmetic block changed at ' + pc)
                if i < count:
                    offset = 2 * (reg(32) - int(start, 16))
                    require(offset >= 0 and block[offset:offset+len(ins)] == ins,
                            'instruction differs from block at ' + pc)
                blocks.append('\t'.join((start, str(i), pc, block)))
            address = data = '-'
            if pc in LOADS:
                base, offset = LOADS[pc]
                address = f'{reg(base)+offset:x}'
                data = read(address, 8)
            result.append('\t'.join((pc, ins, address, data)))
            if i < count:
                stopped('s')
        steps = steps[count:]
    require(not steps and not exits and ask('c') == 'W00', 'incomplete guest execution')
    return [('\n'.join(lines) + '\n').encode() for lines in (result, blocks, pointers, continuations, handlers)]


def directory_digest(directory):
    digest = hashlib.sha256()
    for path in sorted(directory.rglob('*')):
        require(not path.is_symlink(), 'unexpected symlink')
        if path.is_file():
            digest.update(path.relative_to(directory).as_posix().encode() + b'\0')
            digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def main(binary, lib, qemu, mode):
    lock = json.loads((ROOT/'ports/shen-jit/v021.lock.json').read_text())
    trace = json.loads((ROOT/'migration/rv64-entry.json').read_text())
    fixture = ROOT/'tests/shen-jit/entry-v021.shen'
    for path, digest in [(binary, lock['binary_sha256']), (fixture, trace['fixture_sha256']),
                         (qemu/'qemu-riscv64', trace['debug_qemu_sha256'])]:
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, 'input drift ' + str(path))
    for path, key in [(lib, 'debug_lib_sha256'), (qemu, 'debug_tools_sha256')]:
        require(directory_digest(path) == trace[key], 'directory drift ' + str(path))
    name = 'buri-memory-' + uuid.uuid4().hex
    args = ['docker', 'run', '--name', name, '--rm', '--network', 'none',
            '--ulimit', 'fsize=50000000:50000000']
    for src, dest in [(binary, 'bin/shen-jit'), (lib, 'lib'), (qemu, 'qemu'), (fixture, 'entry.shen')]:
        args.extend(['-v', f'{src}:/w/{dest}:ro'])
    args.extend(['-e', 'SHEN_JIT_PERF_MAP=1', '-w', '/w', '-e', 'LD_LIBRARY_PATH=/w/qemu',
                 trace['debug_container'], 'timeout', '85', '/w/qemu/qemu-riscv64', '-R', '0x100000000',
                 '-g', '1234', '/w/bin/shen-jit', 'eval', '-m', 'native', '-l', 'entry.shen'])
    with subprocess.Popen(args, stdout=subprocess.DEVNULL) as guest:
        try:
            time.sleep(1)
            relay = 'exec 3<>/dev/tcp/127.0.0.1/1234; cat <&3 & cat >&3'
            with subprocess.Popen(['docker', 'exec', '-i', name, 'bash', '-ec', relay],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
                try:
                    data, blocks, pointers, continuations, handlers = sample(
                        proc, mode != 'memory', mode in ('--slow', '--primitive'), mode == '--primitive')
                finally:
                    proc.stdin.close()
            require(guest.wait(timeout=10) == 0, 'guest failed')
        finally:
            if guest.poll() is None:
                subprocess.run(['docker', 'stop', '-t', '1', name], timeout=10,
                               stdout=subprocess.DEVNULL)
    require(hashlib.sha256(data).hexdigest() == trace['memory_sha256'], 'memory drift')
    if mode == '--primitive':
        require(continuations == (ROOT/'migration/rv64-slow.tsv').read_bytes(), 'continuation drift')
    if mode in ('--slow', '--primitive'):
        require(pointers == (ROOT/'migration/rv64-arity.tsv').read_bytes(), 'arity drift')
    if mode in ('--arity', '--slow', '--primitive'):
        require(blocks == (ROOT/'migration/rv64-blocks.tsv').read_bytes(), 'block drift')
    sys.stdout.buffer.write({'memory': data, '--blocks': blocks, '--arity': pointers,
                             '--slow': continuations, '--primitive': handlers}[mode])


if __name__ == '__main__':
    mode = sys.argv[1] if sys.argv[1:2] in (['--blocks'], ['--arity'], ['--slow'], ['--primitive']) else 'memory'
    args = sys.argv[2:] if mode != 'memory' else sys.argv[1:]
    if len(args) != 3:
        sys.exit('usage: capture-rv64-memory.py [--blocks|--arity|--slow|--primitive] ELF LIB_DIRECTORY QEMU_DIRECTORY')
    main(*(Path(arg).resolve(strict=True) for arg in args), mode=mode)
