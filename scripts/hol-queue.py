"""Show work candidates from source and object manifests. No proof judgments."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'migration'


def rows():
    work = json.loads((DATA/'queue.json').read_text())
    tasks = {t['source']: t for t in work['tasks'] if 'source' in t}
    sources = json.loads((DATA/'sources.json').read_text())['files']
    bindings = {f['path']: f['sha256'] for f in sources}
    snapshots = {}
    for lane in ('core', 'jit'):
        with (DATA/f'{lane}-818.jsonl').open() as stream:
            records = list(map(json.loads, stream))
        if len(records) != len(bindings) or {r['path']:r['source'] for r in records} != bindings:
            sys.exit(f'{lane} snapshot does not match tracked inventory')
        for entry in records:
            if 'object' in entry:
                snapshots.setdefault(entry['path'], {})[lane] = entry
    # Recovery evidence is additive. It may repeat a module whose object was
    # already captured, because its independent query transcript is new.
    recovery = DATA / 'recovery-818.jsonl'
    with recovery.open() as stream:
        for entry in map(json.loads, stream):
            path = entry['path']
            if bindings.get(path) != entry['source']:
                sys.exit(f'unbound recovery source: {path}')
            lanes = snapshots.setdefault(path, {})
            if 'object' not in entry or 'recovery' in lanes:
                sys.exit(f'invalid recovery entry: {path}')
            lanes['recovery'] = entry
    with (DATA/'arm-819.jsonl').open() as stream:
        for entry in map(json.loads,stream):
            path = entry['path']
            if (not path.startswith('ports/arm/') or bindings.get(path) != entry['source']
                    or path in snapshots or not entry.get('object')):
                sys.exit(f'invalid ARM observation: {path}')
            snapshots[path] = {'arm819':entry}
    # The two Islaris builds reuse logical names for different trace
    # objects. Keep observations indexed by source path throughout.
    for lane, filename, prefix, namespace in (
            ('islaris819', 'islaris-819.jsonl', 'ports/arm/islaris/', 'isla.'),
            ('spike819', 'spike-819.jsonl', 'spikes/jit-in-model-aarch64/coq/', 'BuriArm.'),
            ('probe819', 'probe-819.jsonl', 'ports/arm/coq/', 'BuriArm.'),
            ('image818', 'image-818.jsonl', 'spikes/image-decode/', 'Buri.'),
            ('lps930', 'lps-930.jsonl', 'spikes/', 'LinuxProcessSemantics.Examples.')):
        with (DATA/filename).open() as stream:
            for entry in map(json.loads, stream):
                path = entry['path']
                if (not path.startswith(prefix) or not entry['module'].startswith(namespace)
                        or bindings.get(path) != entry['source'] or path in snapshots
                        or not entry.get('object') or not entry.get('glob') or not entry.get('queries')):
                    sys.exit(f'invalid {lane} observation: {path}')
                snapshots[path] = {lane:entry}
    with (DATA/'audits-818.jsonl').open() as stream:
        for entry in map(json.loads, stream):
            path = entry['path']
            if not path.startswith('rocq/Audit') or bindings.get(path) != entry['source']:
                sys.exit(f'unbound audit source: {path}')
            snapshots.setdefault(path, {})['audit'] = entry
    harness = json.loads((DATA/'harness-818.jsonl').read_text())
    path = 'tests/shen-jit/JitDiffLib.v'
    if harness['path'] != path or bindings.get(path) != harness['source']:
        sys.exit('unbound JIT harness')
    snapshots[path] = {'harness':harness}
    typed = {s['module'] for path,lanes in snapshots.items() if tasks.get(path,{}).get('state') == 'typed'
             for s in lanes.values()}
    for source in sources:
        path = source['path']
        lanes = snapshots.get(path, {})
        task = tasks.get(path, {})
        seen = {s['module'] for s in lanes.values()}
        local = {ref for s in lanes.values() for ref in s['referenced_modules']
                 if ref.startswith(('Buri.', 'BuriArm.', 'isla.instructions.buri_chez_add.', 'LinuxProcessSemantics.Examples.'))} - seen
        remaining = sorted(local - typed)
        queries = sorted(lane for lane,s in lanes.items() if s['queries'])
        if not lanes:
            step = 'capture_object'
        elif len(seen) != 1 or len({tuple(s['declarations']) for s in lanes.values()}) != 1:
            step = 'reconcile'
        elif path.startswith('rocq/Audit'):
            step = 'map_audit'
        elif not queries:
            step = 'capture_queries'
        elif task.get('state') == 'partial':
            step = 'complete_translation'
        elif task.get('state') == 'typed':
            step = 'semantic_review'
        elif remaining:
            step = 'waiting_for_definitions'
        else:
            step = 'inspect_translation'
        yield dict(source=path, sha256=source['sha256'], next=step, objects=sorted(lanes),
                   queries=queries, remaining_references=remaining, proof='UNKNOWN')


def jit_rows():
    """Historical dependencies for the JIT track. No release proof inference."""
    priority = ('reconcile', 'capture_object', 'capture_queries', 'complete_translation',
                'inspect_translation', 'semantic_review', 'waiting_for_definitions')
    selected = (row for row in rows() if 'jit' in row['objects'])
    return sorted(selected, key=lambda r: (priority.index(r['next']),
                                          len(r['remaining_references']), r['source']))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jit', action='store_true', help='only the historical JIT object graph')
    parser.add_argument('actions', nargs='*')
    args = parser.parse_args()
    for row in (jit_rows() if args.jit else rows()):
        if not args.actions or row['next'] in args.actions:
            print(json.dumps(row, sort_keys=True))
