"""Compare serialized statement bytes only. Never evaluate returned artifacts."""
import argparse
import json
import re
from pathlib import Path

LIMIT = 16 * 1024 * 1024


def statements(data, namespace):
    result = {}
    if not data or len(data) > LIMIT or not data.endswith(b'\n'):
        raise ValueError('empty, oversized or truncated term file')
    for row in data[:-1].split(b'\n'):
        label, sep, term = row.partition(b'\t')
        theory, dot, name = label.partition(b'.')
        if (not dot or theory != namespace or not re.fullmatch(rb'[A-Za-z0-9_]+', name)
                or not sep or not term or b'\t' in term or name in result):
            raise ValueError('malformed label, wrong theory or duplicate statement')
        result[name] = term
    return result


def compare(reviewed, returned, source, target):
    expected = statements(reviewed, source)
    actual = statements(returned, target)
    if not actual.items() <= expected.items():
        raise ValueError('unexpected goal or changed statement')
    return {'matched': sorted(k.decode() for k in actual),
            'missing': sorted(k.decode() for k in expected.keys() - actual.keys()),
            'proof_validity': 'NOT_EVALUATED'}


def read(path):
    with path.open('rb') as stream:
        return stream.read(LIMIT + 1)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reviewed', type=Path)
    parser.add_argument('returned', type=Path)
    parser.add_argument('--source', required=True, help='reviewed namespace')
    parser.add_argument('--target', required=True, help='worker namespace')
    parser.add_argument('--partial', action='store_true', help='allow incomplete statement sets')
    args = parser.parse_args()
    try:
        report = compare(read(args.reviewed), read(args.returned),
                         args.source.encode(), args.target.encode())
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, sort_keys=True))
    if report['missing'] and not args.partial:
        raise SystemExit(1)
