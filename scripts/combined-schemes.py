"""Supplement missing Combined Scheme names without modifying captured glob data."""
import re


def supplemented(module, records, raw, definitions):
    entries = [(r, False) for r in records]
    for key, meta in definitions.items():
        if meta.get('kind') != 'Combined Scheme' or meta['source'] != f'rocq/{module}.v':
            continue
        owner, scope, label = key.split('.')
        if owner != module:
            raise ValueError('wrong scheme owner '+key)
        pattern = rb'^Combined Scheme (' + re.escape(label.encode()) + rb') from ([^.]*)\.'
        match, = re.finditer(pattern, raw, re.M)
        members = [m.strip() for m in match[2].decode().split(',')]
        if members != meta['members']:
            raise ValueError('scheme members changed '+key)
        indices = []
        for member in members:
            index, = [i for i, (r, _) in enumerate(entries)
                      if r.startswith('def ') and r.endswith(f' {scope} {member}')]
            indices.append(index)
        if any(r.endswith(f' {scope} {label}') for r in records):
            raise ValueError('scheme already captured '+key)
        span = f'{match.start(1)}:{match.end(1)-1}'
        entries.insert(max(indices)+1, (f'def {span} {scope} {label}', True))
    return entries
