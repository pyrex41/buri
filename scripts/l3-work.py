"""Print resumable L3 statement assignments. This never evaluates proof evidence."""
import argparse
import hashlib
import json
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def inventory():
    data = ROOT / 'migration'
    queue = json.loads((data / 'l3-queue.json').read_bytes())
    manifest = json.loads((data / 'l3-021.json').read_bytes())
    installed = json.loads((data / 'installed-021.json').read_bytes())
    if (queue['release'] != installed['revision'] or queue['source_kind'] != 'empirical'
            or queue['proof_authority'] != 'HOL4' or not (ROOT / queue['review_gate']).is_file()):
        raise ValueError('release, review or evidence boundary drift')
    for group in (manifest, installed):
        for name, expected in group['inputs'].items():
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
                raise ValueError('changed replay input '+name)
    if queue['source'] not in installed['inputs']:
        raise ValueError('unbound sample source')
    if not set(queue['prerequisites']) <= manifest['goals'].keys():
        raise ValueError('unknown prerequisite')
    return queue, manifest


def assignments(queue, manifest):
    tasks = {t['id']: t for t in queue['tasks']}
    if len(tasks) != len(queue['tasks']):
        raise ValueError('duplicate task')
    graph = TopologicalSorter()
    for name, task in tasks.items():
        if not set(task['after']) <= tasks.keys():
            raise ValueError('unknown dependency for '+name)
        graph.add(name, *task['after'])
    available = set()
    for name in graph.static_order():
        task = tasks[name]
        waiting = sorted(set(task['after']) - available)
        if task['state'] == 'local_counterexample':
            if (waiting or task['theorem'] not in manifest['goals']
                    or task['replay'] != 'make hol-l3-021'):
                raise ValueError('unbound local result '+name)
            available.add(name)
        elif task['state'] != 'UNKNOWN':
            raise ValueError('unrecognized scheduling state '+name)
        yield {**task, 'waiting_for': waiting,
               'ready_for_statement': not waiting and name not in available}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ready', action='store_true', help='limit to unblocked statement drafts')
    args = parser.parse_args()
    queue, manifest = inventory()
    rows = list(assignments(queue, manifest))
    print(json.dumps({**queue, 'tasks': [r for r in rows if not args.ready or r['ready_for_statement']]},
                     indent=2))


if __name__ == '__main__':
    main()
