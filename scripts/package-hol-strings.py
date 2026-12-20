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


def sections(value, optional):
    literal = r'"(?:[^"]|"")*"'
    tail = rf', (?:\(Some ({literal})\)|None)' if optional else ''
    entry = re.compile(rf'\(({literal}), ({literal}){tail}\)')
    pos = 1
    terms = []
    while value[pos:].strip():
        while value[pos].isspace():
            pos += 1
        match = entry.match(value, pos)
        if not match:
            raise ValueError(f'bad section at {pos}')
        fields = [json.dumps(x[1:-1].replace('""', '"')) if x else None for x in match.groups()]
        pair = f'pairSyntax.mk_pair (stringSyntax.fromMLstring {fields[0]}, stringSyntax.fromMLstring {fields[1]})'
        if optional:
            option = (f'optionSyntax.mk_some (stringSyntax.fromMLstring {fields[2]})'
                      if fields[2] else 'optionSyntax.mk_none stringSyntax.string_ty')
            pair = f'pairSyntax.mk_pair ({pair}, {option})'
        terms.append(pair)
        pos = match.end()
        if value[pos:] == ']':
            return 'listSyntax.mk_list ([\n  ' + ',\n  '.join(terms) + '], ' + (
                '``:(string # string) # string option``)' if optional else '``:string # string``)')
        if value[pos] != ';':
            raise ValueError(pos)
        pos += 1
    raise ValueError('unterminated section list')


for module, count in [('ChezNpCaptureInput', 4), ('ChezPrimRawInput', 2),
                      ('ChezNpLanguagesInput', 3), ('PrimitiveSources', 4), ('Prims2Sources', 16),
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
        elif typ in ('list (string * string)', 'list (string * string * option string)'):
            lines.append(f"val literal = {sections(value, 'option' in typ)};")
            lines.append(f'val {name}_def = Define `{name} = ^literal`;')
            continue
        elif typ in ('list (string * string * nat * nat)', 'list (nat * nat)') and value.startswith('[') and value.endswith(']'):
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
