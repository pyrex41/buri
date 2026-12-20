"""Schedule inert work packets. No evaluation of resources or proof judgments."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'migration'
STATES = ('todo', 'deferred', 'candidate', 'counterexample_report')


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'))


def inventory():
    campaign = json.loads((DATA/'campaign.json').read_text())
    if campaign['proof_work'] != 'blocked_pending_G1':
        raise ValueError('review scheduling policy after G1')
    for path, expected in campaign['inputs'].items():
        if digest((ROOT/path).read_bytes()) != expected:
            raise ValueError('stale campaign input '+path)
    files = {f['source']:f for f in campaign['sources']}
    stages = {r['source']:r for r in json.loads((DATA/'queue.json').read_text())['tasks']
              if 'source' in r}
    cache = {}
    jobs = {}
    for r in runpy.run_path(str(ROOT/'scripts/declaration-queue.py'))['rows']():
        if r['action'] not in ('review_statement','translate_goal'):
            continue
        name, path = r['qualified'], r['path']
        if name in jobs:
            raise ValueError('ambiguous declaration '+name)
        if path not in cache:
            cache[path] = (ROOT/path).read_bytes()
            if digest(cache[path]) != files[path]['sha256']:
                raise ValueError('stale source '+path)
        src = dict(path=path, sha256=r['source'], name_span=r['span'],
                   line=1+cache[path].count(b'\n',0,int(r['span'].split(':')[0])))
        identity = dict(id=name, source=src, term_sha256=r.get('goal'),
                        declaration=r['lexical_kind'], glob=r['glob'])
        if 'capture' in r:
            identity['capture'] = r['capture']
        stage = stages.get(path,{})
        theory = 'hol4/buri'+Path(path).stem+'Script.sml'
        if r.get('goal'):
            identity['theory'] = dict(path=theory,sha256=campaign['inputs'][theory])
        jobs[name] = dict(**identity, binding=digest(encode(identity).encode()),
                          statement_task=r['action'], statement_check=stage.get('check'),
                          pending_modules=files[path]['remaining_references'],
                          proof_dependencies=None, proof='UNKNOWN', proof_gate='blocked_pending_G1',
                          state='todo', resources=[], needs=[], attempts=[])
    for resource in json.loads((DATA/'meta-resources.json').read_text()):
        for name in resource['goals']:
            jobs[name].setdefault('meta_spec_hints',[]).append(resource)
    return jobs


def apply_notes(jobs, notes):
    for note in notes:
        if set(note) != {'id','binding','state','needs','resources','attempts'}:
            raise ValueError('unexpected work record fields')
        job = jobs[note['id']]
        if note['binding'] != job['binding'] or job.get('annotated'):
            raise ValueError('duplicate or stale binding '+job['id'])
        if note['state'] not in STATES:
            raise ValueError('invalid planning state')
        for key in ('needs','resources','attempts'):
            if not isinstance(note[key],list):
                raise ValueError('expected a list for '+key)
        for dep in note['needs']:
            if dep not in jobs or dep == job['id']:
                raise ValueError('unknown or self dependency')
        for ref in note['resources']:
            if set(ref) != {'kind','locator','sha256'} or not all(
                    isinstance(v,str) and v.strip() for v in ref.values()):
                raise ValueError('invalid resource')
            h = ref['sha256']
            if len(h)!=64 or not all(c in '0123456789abcdef' for c in h):
                raise ValueError('invalid resource digest')
            if ref['locator'].startswith('repo:'):
                rel = Path(ref['locator'][5:])
                if rel.is_absolute() or '..' in rel.parts:
                    raise ValueError('invalid local path')
                local = ROOT/rel
                if not local.resolve().is_relative_to(ROOT) or not local.is_file():
                    raise ValueError('invalid local resource')
                if digest(local.read_bytes()) != h:
                    raise ValueError('stale resource '+str(rel))
        if not all(isinstance(a,str) and a.strip() for a in note['attempts']):
            raise ValueError('invalid attempt')
        if note['state']!='todo' and not note['attempts']:
            raise ValueError('record a reason or handoff')
        job.update(note, annotated=True)
    for job in jobs.values():
        job['unresolved_needs'] = {dep:jobs[dep]['state'] for dep in job['needs']}
        job['permitted_work'] = 'statement_and_resource_review'
    from graphlib import TopologicalSorter
    order = TopologicalSorter({k:j['needs'] for k,j in jobs.items()})
    return list(order.static_order())


def shard(name, count):
    return int(digest(name.encode()),16) % count


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--shard', default='0/1', help='zero-based INDEX/COUNT')
    p.add_argument('--limit',type=int)
    p.add_argument('--state',choices=STATES)
    p.add_argument('--module')
    p.add_argument('--after',help='resume after this ID on the same snapshot')
    p.add_argument('--id')
    p.add_argument('--independent',action='store_true',help='omit tasks with explicit outstanding needs')
    p.add_argument('--summary',action='store_true')
    p.add_argument('--template',action='store_true')
    p.add_argument('--notes',type=Path,default=DATA/'work')
    args=p.parse_args()
    index,count=map(int,args.shard.split('/'))
    if not 0<=index<count or args.limit is not None and args.limit<1:
        p.error('invalid shard or limit')
    if args.template and not args.id:
        p.error('--template requires --id')
    if not args.notes.is_dir():
        p.error('missing notes directory')
    jobs=inventory()
    order=apply_notes(jobs,(json.loads(f.read_text()) for f in sorted(args.notes.glob('*.json'))))
    if args.id and args.id not in jobs:
        p.error('unknown obligation')
    if args.after:
        if args.after not in jobs or shard(args.after,count)!=index:
            p.error('cursor outside shard')
        order=order[order.index(args.after)+1:]
    selected=[jobs[k] for k in order if shard(k,count)==index
              and (not args.independent or not jobs[k]['needs'])
              and (not args.id or k==args.id)
              and (not args.module or Path(jobs[k]['source']['path']).stem==args.module)
              and (not args.state or jobs[k]['state']==args.state)][:args.limit]
    if args.summary:
        print(encode(dict(total=len(selected),states=collections.Counter(j['state'] for j in selected),
                          tasks=collections.Counter(j['statement_task'] for j in selected))))
    else:
        for job in selected:
            if args.template:
                job={k:job[k] for k in ('id','binding','state','needs','resources','attempts')}
            print(encode(job))


if __name__=='__main__':
    try:
        main()
    except (KeyError,ValueError,OSError) as error:
        sys.exit(str(error))
