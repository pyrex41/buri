"""Build disjoint work packages and check inert returns against the local inventory."""
import argparse
import collections
import functools
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
QUEUE = runpy.run_path(str(ROOT/'scripts/proof-shards.py'))
RUN = runpy.run_path(str(ROOT/'scripts/package-runner.py'))['run']
COUNT = 4


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def serialize(obj):
    return (json.dumps(obj,indent=2,ensure_ascii=True)+'\n').encode()


@functools.lru_cache(maxsize=1)
def historical_modules():
    modules = {}
    for lane in ('core', 'jit'):
        with (ROOT/f'migration/{lane}-818.jsonl').open() as records:
            for entry in map(json.loads, records):
                if 'object' in entry:
                    modules.setdefault(entry['module'], entry)
    return modules


def review_sources(module):
    modules = historical_modules()
    pending = ['Buri.' + module]
    seen = set()
    while pending:
        key = pending.pop()
        if key in seen:
            continue
        seen.add(key)
        record = modules[key]
        path = record['path']
        if sha((ROOT/path).read_bytes()) != record['source']:
            raise ValueError('historical source drift ' + path)
        yield path
        pending.extend(ref for ref in record['referenced_modules'] if ref.startswith('Buri.'))


def packages():
    jobs = QUEUE['inventory']()
    notes = (json.loads(f.read_text()) for f in sorted((ROOT/'migration/work').glob('*.json')))
    QUEUE['apply_notes'](jobs,notes)
    groups = collections.defaultdict(list)
    for job in jobs.values():
        module = Path(job['source']['path']).stem
        stage = 'review' if job['term_sha256'] else 'translate'
        if 'lps930' in job.get('capture', {}):
            # Multiple Linux process examples use CfDefs, CfRun, etc.
            module = job['capture']['lps930']['module']
        groups[module,stage].append(job)
    for (module,stage),items in sorted(groups.items()):
        for offset in range(0,len(items),COUNT):
            part = items[offset:offset+COUNT]
            yield f'{module}-{stage}-{offset//COUNT+1:03}',stage,part
    yield 'demo','solve',[]


def release_packages():
    jobs, _ = runpy.run_path(str(ROOT/'scripts/production-wave.py'))['wave']()
    record = json.loads((ROOT/'migration/entry-v021.json').read_bytes())
    lock = json.loads((ROOT/'ports/shen-jit/v021.lock.json').read_bytes())
    if (record['revision'] != lock['commit'] or lock['release'] != 'v0.21'
            or record['release_goal_status'] != 'UNKNOWN'):
        raise ValueError('unexpected release scope')
    groups = {
        'arity': 'ordinary alternate zero_count ordinary_witness',
        'headers': 'foreign other_tag other_header',
        'arithmetic': 'arith_add arith_sub',
        'function': 'register_materialization arity_exit function_add function_sub',
        'tags': 'tags_classification_and_decomposition tags_aligned_roundtrip',
        'object-headers': 'headers_extract headers_unique_encoding',
        'sizes': 'sizes_payload_minimal sizes_extent_supported',
        'allocation': 'allocation_fast_interval allocation_slow_outcome',
        'roots': 'roots_push_growth_or_fatal roots_pop_preserves_prefix roots_growth_boundary',
        'copy': 'copy_stationary_routes copy_forwarding_routes',
        'closure': 'closure_layout_and_captures closure_failure_and_frame',
        'exception': 'exception_success exception_null',
        'layout': 'layout_copy_tags layout_object_header',
        'paths': 'path_witness',
        'format8': 'format8_injective format8_bytes',
        'sealed': 'sealed_stable sealed_late_bind sealed_missing mutable_current',
        'inline': 'inline_other_cell inline_restore_twice inline_alloc_failure',
    }
    terms = record['release_goals']
    ids = ['Entry021.'+key for names in groups.values() for key in names.split()]
    if sorted(ids) != sorted(terms):
        raise ValueError('release package coverage changed')
    for family, names in groups.items():
        items = []
        for label in names.split():
            key = 'Entry021.' + label
            items.append(dict(id=key, term_sha256=terms[key], state='todo',
                              revision=record['revision'], proof='UNKNOWN',
                              proof_gate=jobs[key]))
        yield 'Entry021-review-'+family, 'review', items


def find(name):
    for spec in (release_packages() if name.startswith('Entry021-') else packages()):
        if spec[0] == name:
            return spec
    raise ValueError('unknown package '+name)


def files(spec):
    name,stage,items = spec
    data = {}
    def add(local,source):
        raw = (ROOT/source).read_bytes()
        if local in data and data[local]!=raw:
            raise ValueError('colliding input '+local)
        data[local] = raw
    add('run.py','scripts/package-runner.py')
    add('TASK.md','migration/PACKAGE-TASK.md')
    add('toolchain.lock.json','hol4/toolchain.lock.json')
    theory = None
    if stage=='solve':
        add('theory/buriProofReplay.sml','hol4/packages/buriProofReplay.sml')
    if name.startswith('Entry021-'):
        if stage != 'review' or spec != find(name):
            raise ValueError('release packages are review only')
        data['TASK.md'] += b'\n' + (ROOT/'migration/RELEASE-TASK.md').read_bytes()
        theory = 'buriJitEntryObligations'
        terms = {j['id']: j['term_sha256'] for j in items}
        for path in ('migration/entry-v021.json', 'ports/shen-jit/v021.lock.json',
                     'migration/rv64-entry.json', 'docs/shen-jit/dispatch.md',
                     'tests/shen-jit/entry-v021.shen', 'migration/jit-bytecode.sha256'):
            add('source/'+path, path)
        record = json.loads(data['source/migration/entry-v021.json'])
        # Reviewer observations are inert. They never set proof state or
        # select the theorem, its premises, or its expected fingerprint.
        notes = json.loads((ROOT/'migration/entry-v021-reviews.json').read_bytes())
        if (notes['manifest_sha256'] == sha(data['source/migration/entry-v021.json'])
                and notes['revision'] == record['revision']):
            selected = {key: notes['reviews'][key] for key in terms}
            for key, note in selected.items():
                if note['packet'] != name or note['term_sha256'] != terms[key]:
                    raise ValueError('misbound release review ' + key)
            data['source/review.json'] = json.dumps(
                dict(notes, reviews=selected), sort_keys=True, indent=2).encode() + b'\n'
        trace = json.loads(data['source/migration/rv64-entry.json'])
        pins = {'hol4/'+model+'Script.sml': digest for model, digest in record['models'].items()}
        pins['hol4/buriJitEntry021Script.sml'] = record['model_sha256']
        pins['migration/rv64-memory.tsv'] = trace['memory_sha256']
        pins['migration/rv64-exits.tsv'] = trace['exits_sha256']
        pins['migration/rv64-entry.tsv'] = trace['trace_sha256']
        for line in data['source/migration/jit-bytecode.sha256'].decode().splitlines():
            digest, path = line.split()
            pins[path] = digest
        for path, expected in pins.items():
            local = ('theory/'+Path(path).name if path.endswith(('.sml','.tsv'))
                     else 'source/'+path)
            add(local,path)
            if sha(data[local]) != expected:
                raise ValueError('release input drift '+path)
    elif name=='demo':
        theory='buriPackageDemo'
        terms={'Demo.reflexive':None,'Demo.transitive':None}
        add('theory/buriPackageDemoScript.sml','hol4/packages/buriPackageDemoScript.sml')
        add('theory/buriTerm.sml','hol4/buriTerm.sml')
    else:
        terms={j['id'].removeprefix('Buri.'):j['term_sha256'] for j in items}
        for j in items:
            path=j['source']['path']
            add('source/'+path,path)
            for ref in j['resources']:
                if ref['locator'].startswith('repo:'):
                    path=ref['locator'][5:]
                    add('source/'+path,path)
        module = Path(items[0]['source']['path']).stem
        if stage == 'translate':
            definitions = json.loads((ROOT/'migration/proof-definitions.json').read_text())
            pending = {key for key in terms if definitions.get(key, {}).get('pending_translation')}
            if pending:
                signatures = runpy.run_path(str(ROOT/'scripts/scheme-types.py'))['check']()
                if not pending.issubset(signatures[module]['goals']):
                    raise ValueError('missing dependent scheme '+module)
                for path in review_sources(module):
                    add('source/'+path, path)
                for path in ('index.json', module+'.txt'):
                    add('source/migration/scheme-types/'+path, 'migration/scheme-types/'+path)
                data['TASK.md'] += (
                    '\nRead source/migration/scheme-types/'+module+'.txt for elaborated Rocq '
                    'types and assumptions. Preserve derivation arguments in motives and '
                    'recursive hypotheses. An induction principle over indices alone '
                    'does not cover these goals. Record gaps in notes.txt.\n').encode()
        if stage in ('review','solve'):
            script=items[0]['theory']['path']
            theory=Path(script).name.removesuffix('Script.sml')
            for path in review_sources(module):
                add('source/'+path,path)
            checker=(ROOT/'scripts/check-hol-module').read_text()
            match=re.search(r'^  '+re.escape(module)+r'\).* manifest=(migration/[\w-]+\.sha256) ',checker,re.M)
            if not match:
                raise ValueError('missing dependency manifest '+module)
            for line in (ROOT/match[1]).read_text().splitlines():
                expected,path=line.split(None,1)
                local=('theory/' if path.startswith('hol4/') or path=='shen/wire.shen'
                       else 'source/'+str(Path(path).parent)+'/')+Path(path).name
                add(local,path)
                if sha(data[local])!=expected:
                    raise ValueError('manifest drift '+path)
            if 'theory/'+Path(script).name not in data:
                raise ValueError('missing theory')
    manifest=dict(schema=1,package=name,stage=stage,theory=theory,terms=terms,
                  goals=items,inputs={k:sha(v) for k,v in sorted(data.items())})
    data['package.json']=serialize(manifest)
    data['return/binding.json']=serialize(dict(package=name,sha256=sha(data['package.json'])))
    data['return/proof.plan']=''.join(k+'\tTODO\n' for k in terms).encode()
    data['return/notes.txt']=b''
    return data


def write(root,data):
    root.mkdir(parents=True,exist_ok=False)
    for path,raw in data.items():
        dest=root/path
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_bytes(raw)


def read_return(folder,data):
    if folder.is_symlink() or {f.name for f in folder.iterdir()}!={'binding.json','proof.plan','notes.txt'}:
        raise ValueError('unexpected return files')
    for file in folder.iterdir():
        if file.is_symlink() or not file.is_file():
            raise ValueError('regular return files required')
        with file.open('rb') as stream:
            raw=stream.read(65537)
        if len(raw)>65536:
            raise ValueError('oversized return')
        raw.decode('utf-8')
        key='return/'+file.name
        if key.endswith('binding.json') and raw!=data[key]:
            raise ValueError('wrong package or stale binding')
        data[key]=raw


def receive(spec,folder,partial):
    data=files(spec)
    read_return(folder,data)
    if partial:
        if not data['return/notes.txt'].strip():
            raise ValueError('partial work needs a handoff')
    else:
        if spec[1]!='solve':
            raise ValueError('proof discharge blocked pending G1')
        with tempfile.TemporaryDirectory() as temp:
            work=Path(temp)/'trusted'
            write(work,data)
            RUN(work,'replay')
    return {p.removeprefix('return/'):raw for p,raw in data.items() if p.startswith('return/')}


def selected_packages(jit=False, release=False):
    if release:
        if jit:
            raise ValueError('select one evidence scope')
        yield from release_packages()
        return
    if not jit:
        yield from packages()
        return
    schedule = runpy.run_path(str(ROOT/'scripts/hol-queue.py'))['jit_rows']()
    by_source = collections.defaultdict(list)
    for spec in packages():
        if spec[2]:
            by_source[spec[2][0]['source']['path']].append(spec)
    for row in schedule:
        yield from by_source[row['source']]


def bundle(directory, jit=False, release=False):
    directory.mkdir(parents=True,exist_ok=False)
    workers=json.loads((ROOT/'migration/l3-queue.json').read_bytes())['workers']
    index=[]
    for spec in selected_packages(jit, release):
        name,stage,items=spec
        data=files(spec)
        archive=directory/(name+'.zip')
        with zipfile.ZipFile(archive,'x') as z:
            for path,raw in sorted(data.items()):
                z.writestr(zipfile.ZipInfo(name+'/'+path),raw,compress_type=zipfile.ZIP_DEFLATED)
        index.append(dict(package=name,stage=stage,workers=workers,sha256=sha(archive.read_bytes()),
                          ids=list(json.loads(data['package.json'])['terms']),
                          deferred=[j['id'] for j in items if j['state']=='deferred']))
    (directory/'index.json').write_bytes(serialize(index))
    print(len(index),'packages in',directory)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest='command',required=True)
    bundler=sub.add_parser('bundle')
    bundler.add_argument('directory',type=Path)
    listing=sub.add_parser('list')
    for parser in (listing, bundler):
        scope = parser.add_mutually_exclusive_group()
        scope.add_argument('--release', action='store_true', help='v0.21 model reviews only')
        scope.add_argument('--jit', action='store_true',
                            help='historical JIT dependencies only, without the demo')
    listing.add_argument('--module')
    listing.add_argument('--stage',choices=['review','translate','solve'])
    for cmd in ('export','receive','replay'):
        p=sub.add_parser(cmd)
        p.add_argument('name')
        if cmd!='replay':
            p.add_argument('directory',type=Path)
        if cmd=='receive':
            p.add_argument('--partial',action='store_true')
    args=cli.parse_args()
    if args.command=='bundle':
        bundle(args.directory, args.jit, args.release)
        return
    if args.command=='list':
        for name,stage,items in selected_packages(args.jit, args.release):
            if args.module and not name.startswith(args.module+'-'):
                continue
            if not args.stage or stage==args.stage:
                print(name,stage,*(j['id'] for j in items))
        return
    spec=find(args.name)
    if args.command=='export':
        write(args.directory,files(spec))
        return
    if args.command=='replay':
        receive(spec,ROOT/'proof-packages'/args.name,False)
        return
    result=receive(spec,args.directory,args.partial)
    if args.partial:
        dest=ROOT/'_build/package-handoffs'/args.name/sha(serialize({k:sha(v) for k,v in result.items()}))
        print('Partial handoff only. Proof UNKNOWN.',dest)
    else:
        dest=ROOT/'proof-packages'/args.name
        print('Replayed against local package.',dest)
    if dest.exists() and not dest.is_symlink() and {f.name for f in dest.iterdir()}==set(result) and all(
            (dest/k).is_file() and not (dest/k).is_symlink() and (dest/k).read_bytes()==v for k,v in result.items()):
        return
    write(dest,result)


if __name__=='__main__':
    try:
        main()
    except (KeyError,ValueError,OSError,subprocess.SubprocessError) as err:
        sys.exit(str(err))
