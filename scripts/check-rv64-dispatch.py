"""Compare QEMU 8.2.2 single-instruction dispatch observations with the fixture."""
import hashlib
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
record = json.loads((root/'migration/rv64-entry.json').read_text())
if len(sys.argv) != 3:
    sys.exit('usage: check-rv64-dispatch.py EVENTS PERF_MAP')
events, perf = map(Path, sys.argv[1:])
if events.stat().st_size > 2**20 or perf.stat().st_size > 2**20:
    sys.exit('unexpectedly large dispatch evidence')
starts = []
for line in perf.read_text().splitlines():
    fields = line.split(maxsplit=2)
    if len(fields) == 3 and fields[2] in ('buri.select', 'dyn-bin'):
        starts.append((int(fields[0], 16), fields[2]))
if sorted(starts) != [(0x13b110, 'buri.select'), (0x13d830, 'dyn-bin'), (0x13df60, 'dyn-bin')]:
    sys.exit('different entry addresses or missing definitions')

code = {}
rows = ['pc\tbytes\tx5\tx6\tx8\tx10\tx11\tx12\tx18\tx28']
destinations = {0x13a73c, 0x13a874, 0x13a964, 0x8b658}
exits = [rows[0]]
awaiting = None
pending = None
for line in events.read_text().splitlines():
    if line.startswith('0x'):
        address, value, *_ = line.split()
        pc = int(address.removesuffix(':'), 16)
        if pc in code or len(value) not in (4, 8):
            sys.exit('ambiguous translation')
        code[pc] = bytes.fromhex(value)[::-1].hex()
    elif line.startswith('Trace '):
        if pending is not None:
            sys.exit('incomplete register dump')
        pending = int(line.split('/')[1], 16)
        registers = []
        seen_pc = False
    elif line.startswith(' pc'):
        if pending is None or seen_pc or int(line.split()[1], 16) != pending:
            sys.exit('dispatch PC mismatch')
        seen_pc = True
    elif line.startswith(' x'):
        if pending is None or not seen_pc:
            sys.exit('unattributed register dump')
        pairs = re.findall(r'x(\d+)/\w+\s+([0-9a-f]{16})\b', line)
        if len(pairs) != 4:
            sys.exit('incomplete register row')
        for index, value in pairs:
            if int(index) != len(registers):
                sys.exit('unexpected register order')
            registers.append(int(value, 16))
        if len(registers) == 32:
            selected = [f'{registers[i]:x}' for i in (5, 6, 8, 10, 11, 12, 18, 28)]
            row = '\t'.join([f'{pending:x}', code[pending], *selected])
            if awaiting is not None:
                if pending != awaiting[6] & ~1 or registers != awaiting:
                    sys.exit('jump destination or registers changed')
                exits.append(row)
                awaiting = None
            elif pending in destinations:
                if len(rows)-1 != sum(record['segments'][:len(exits)-1]):
                    sys.exit('unexpected destination inside dispatch segment')
            else:
                rows.append(row)
                if code[pending] == '0283':
                    awaiting = registers
            pending = None

observed = ('\n'.join(exits)+'\n').encode()
if awaiting is not None or len(exits) != 6:
    sys.exit('missing jump destinations')
if observed != (root/'migration/rv64-exits.tsv').read_bytes() or (
        hashlib.sha256(observed).hexdigest() != record['exits_sha256']):
    sys.exit('changed jump observations')
expected = (root/'migration/rv64-entry.tsv').read_bytes()
if pending is not None or ('\n'.join(rows)+'\n').encode() != expected:
    sys.exit('dispatch observations changed')
if hashlib.sha256(expected).hexdigest() != record['trace_sha256']:
    sys.exit('stale dispatch fixture')
print(json.dumps(dict(kind='empirical', dispatches=len(rows)-1, destinations=len(exits)-1, proof='UNKNOWN',
                      events_sha256=hashlib.sha256(events.read_bytes()).hexdigest(),
                      map_sha256=hashlib.sha256(perf.read_bytes()).hexdigest())))
