"""Replay the conditional arithmetic theorems over captured instruction bytes."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'migration'
record = json.loads((DATA/'installed-021.json').read_bytes())
lock = json.loads((ROOT/'ports/shen-jit/v021.lock.json').read_bytes())
trace = json.loads((DATA/'rv64-entry.json').read_bytes())
entry = json.loads((DATA/'entry-v021.json').read_bytes())
if (record['revision'] != lock['commit'] or lock['release'] != 'v0.21'
        or trace['revision'] != lock['commit'] or entry['revision'] != lock['commit']
        or trace['binary_sha256'] != lock['binary_sha256'] or trace['kind'] != 'empirical'
        or record['installation'] != 'UNKNOWN' or record['scope'] != 'conditional_byte_model'):
    raise SystemExit('unexpected byte model scope')


review = record['review']
if (review['evidence'] != 'independent_agent_review_only'
        or review['goals'].keys() != record['goals'].keys()
        or review['revision'] != record['revision']):
    raise SystemExit('installed review coverage drift')
for name, term in record['goals'].items():
    note = review['goals'][name]
    if (note['verdict'] != 'approved_local_model' or note['term_sha256'] != term
            or not note['scope']):
        raise SystemExit('missing installed model approval '+name)
for name in ('Bytes', 'Image', 'Contracts', 'Jump'):
    path = 'hol4/installed/'+name+'.sml'
    if review['models'][path] != record['inputs'][path]:
        raise SystemExit('installed review dependency drift '+path)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source(name):
    data = (ROOT/name).read_bytes()
    if digest(data) != record['inputs'][name]:
        raise SystemExit('changed byte model input '+name)
    return data


def conclusions(path):
    result = {}
    for row in path.read_bytes().splitlines():
        name, term = row.split(b'\t', 1)
        if name.decode() in result:
            raise SystemExit('duplicate goal')
        result[name.decode()] = digest(term)
    return result


for path in record['inputs']:
    source(path)
with tempfile.TemporaryDirectory(prefix='buri-installed-') as tmp:
    work = Path(tmp)
    for model in ['buriRVEntryStep','buriRVArithmetic021','buriRVDispatch','buriRVFunction021']:
        name = model+'Script.sml'
        data = source('hol4/'+name)
        if digest(data) != entry['models'][model]:
            raise SystemExit('release model drift '+model)
        (work/name).write_bytes(data)
    (work/'buriTerm.sml').write_bytes(source('hol4/buriTerm.sml'))
    for key,name in [('trace','entry'),('memory','memory'),('exits','exits')]:
        filename = 'rv64-'+name+'.tsv'
        data = source('migration/'+filename)
        if digest(data) != trace[key+'_sha256']:
            raise SystemExit('changed trace '+name)
        (work/filename).write_bytes(data)
    (work/'rv64-blocks.tsv').write_bytes(source('migration/rv64-blocks.tsv'))

    def fragment(name):
        return source('hol4/installed/'+name+'.sml').decode()
    pieces = [fragment(n) for n in ('Header','Bytes','Image','Contracts','Jump')]
    pieces += ['val _ = buriTerm.emit "Installed021." goals;',
               'val _ = OS.FileSys.rename {old="buriInstalled021.terms",new="registered.terms"};',
               source('hol4/production/Replay.sml').decode(), fragment('Controls'), fragment('Blocks'),
               source('hol4/production/Arithmetic.sml').decode(),
               fragment('Fetch'), fragment('Execution'), fragment('Witness'), fragment('Transfer'),
               'val _ = writeChecked ();', 'val _ = export_theory();']
    (work/'buriInstalled021Script.sml').write_text('\n'.join(pieces))
    subprocess.run([ROOT/'scripts/hol4','-j2','buriInstalled021Theory.uo'],
                   cwd=work, check=True, timeout=420)
    registered = conclusions(work/'registered.terms')
    checked = conclusions(work/'buriInstalled021.terms')
    # Replay.sml uses the original Entry021 serializer prefix.
    if (len(registered) != 5 or registered != record['goals']
            or checked != {name.replace('Installed021.', 'Entry021.', 1): h
                           for name,h in registered.items()}):
        raise SystemExit('installed theorem mismatch')
    lines = (work/'.hollogs/buriInstalled021Theory').read_text().splitlines()
    if [s.split()[1] for s in lines if s.startswith('BURI_INSTALLED_CONTROL ')] != record['controls']:
        raise SystemExit('installed controls mismatch')
    print(json.dumps(dict(checked=registered, installation='UNKNOWN',
                          controls=record['controls']),sort_keys=True))
