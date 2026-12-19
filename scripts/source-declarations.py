#!/usr/bin/env python3
"""Emit a source-bound declaration inventory for every tracked Rocq file.

This is lexical evidence.  It does not elaborate Rocq, inspect proof terms, or
decide whether a proposition is true.  The explicit status fields are there to
prevent a source scan from being mistaken for proof evidence.
"""
from __future__ import annotations

import hashlib
import json
import re
import runpy
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "migration" / "source-declarations.json"
lexical = runpy.run_path(str(ROOT / 'scripts' / 'hol-inventory.py'))
commands = lexical['commands']
DECL = re.compile(lexical['HEAD'].pattern.replace('|Import|Include)', '|Import|Export|Include)'), re.S)


def evidence(kind: str) -> str:
    if kind in {'Axiom', 'Axioms', 'Parameter', 'Parameters', 'Variable',
                'Variables', 'Hypothesis', 'Hypotheses', 'Context'}:
        return 'assumption-declaration'
    if kind in {'Theorem', 'Lemma', 'Corollary', 'Fact', 'Proposition','Remark'}:
        return 'proposition-source'
    if kind in {'Example'}:
        return 'example-source-unreviewed'
    if kind in {'Admitted', 'Abort', 'Conjecture', 'Conjectures'}:
        return 'unresolved-source-marker'
    return 'definition-or-tooling-source'


def scan(path: str) -> dict:
    data = (ROOT / path).read_bytes()
    text = data.decode('utf-8-sig')
    bom = 3 if data.startswith(b'\xef\xbb\xbf') else 0
    rows = []
    scopes = []
    for start, end, command in commands(text):
        match = DECL.match(command)
        if not match:
            continue
        kind, rest = match.groups()
        rest = rest.strip()
        label = rest if kind in {'Require', 'Import', 'Include', 'Export', 'Print Assumptions'} else re.split(r'[\s:({]', rest)[0]
        alias = None
        if kind == 'Module':
            rest = re.sub(r'^(?:Import|Export|Type)\s+', '', rest)
            label = rest.split()[0]
            alias_match = re.match(r'([^\s:=]+)\s*:=\s*(.+)$', rest)
            if alias_match:
                label, alias = alias_match.groups()
        if kind in {'Section', 'Module'} and alias is None:
            scopes.append(label)
        rows.append({
            'char_start': start,
            'char_end_exclusive': end,
            'byte_start': bom + len(text[:start].encode('utf-8')),
            'byte_end_exclusive': bom + len(text[:end].encode('utf-8')),
            'line': text.count('\n', 0, start) + 1,
            'kind': kind,
            'label': label,
            'alias': alias,
            'scope': list(scopes),
            'evidence_kind': evidence(kind),
            'proof_status': ('UNKNOWN' if kind in {'Theorem', 'Lemma', 'Corollary', 'Fact', 'Proposition', 'Remark', 'Example', 'Conjecture', 'Conjectures'} else 'NOT_APPLICABLE'),
        })
        if kind == 'End' and scopes:
            scopes.pop()
    return {'path': path, 'sha256': hashlib.sha256(data).hexdigest(), 'declarations': rows}


def inventory() -> dict:
    paths = subprocess.check_output(['git', 'ls-files', '-z', '*.v'], cwd=ROOT).decode().split('\0')
    files = [scan(path) for path in paths if path]
    return {
        'schema': 'buri-source-declarations-1',
        'status': 'source_scan',
        'evidence': 'lexical only; no Rocq elaboration or proof validation',
        'base': '0a33959f158c27337798cd33c73da456d9c40b98',
        'files': files,
    }


if __name__ == '__main__':
    result = inventory()
    encoded = json.dumps(result, sort_keys=True, separators=(',', ':')) + '\n'
    if sys.argv[1:] == ['--json']:
        sys.stdout.write(encoded)
        sys.exit(0)
    if sys.argv[1:] == ['--write']:
        OUT.write_text(encoded)
    elif sys.argv[1:] or (OUT.exists() and OUT.read_text() != encoded):
        sys.exit('source declaration inventory mismatch or invalid arguments')
    print(len(result['files']), 'files,', sum(len(f['declarations']) for f in result['files']), 'lexical declarations')
