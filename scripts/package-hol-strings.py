"""Package the inert Rocq string and left-associated span literals for HOL4."""
import json
import re
import sys
from pathlib import Path


def span(text):
    fields = json.loads('[' + text.strip()[1:-1] + ']')
    if len(fields) not in (2, 4) or not all(type(n) is int and n >= 0 for n in fields[-2:]):
        raise ValueError(text)
    term = json.dumps(fields[0])
    for field in fields[1:]:
        term = f'({term}, {json.dumps(field)})'
    return term


for module, count in [('PrimitiveSources', 4), ('Prims2Sources', 16),
                      ('StockDivisionInput', 1), ('PatchedPrimitiveSources', 2)]:
    raw = Path(f'rocq/{module}.v').read_text()
    declarations = raw.split('\nDefinition ')[1:]
    if len(declarations) != count:
        raise ValueError(module)
    lines = ['open HolKernel Parse boolLib bossLib arithmeticTheory stringTheory listTheory;',
             f'val _ = new_theory "buri{module}";']
    for decl in declarations:
        name, typ, value = re.fullmatch(r'(\w+) : (.*?) := (.*)\.', decl.strip(), re.S).groups()
        if typ == 'string':
            if not re.fullmatch(r'"(?:[^"]|"")*"', value):
                raise ValueError(name)
            term = json.dumps(value[1:-1].replace('""', '"'))
            lines.append(f'val literal = stringSyntax.fromMLstring {term};')
            lines.append(f'val {name}_def = Define `{name} = ^literal`;')
            continue
        elif typ == 'list (string * string * nat * nat)' and value.startswith('[') and value.endswith(']'):
            term = '[' + ';\n  '.join(map(span, value[1:-1].split(';'))) + ']'
        elif typ in ('string * string * nat * nat', 'nat * nat'):
            term = span(value)
        else:
            raise ValueError(typ)
        lines.extend([f'Definition {name}_def:', f' {name} = {term}', 'End'])
    lines.append('val _ = export_theory();')
    path = Path(f'hol4/buri{module}Script.sml')
    data = ('\n'.join(lines) + '\n').encode('ascii')
    if sys.argv[1:] == ['--write']:
        path.write_bytes(data)
    elif data != path.read_bytes():
        sys.exit(f'{path} literal packaging drift')
