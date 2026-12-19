"""Package lexical source evidence only. Never infer theorem status."""
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = '0a33959f158c27337798cd33c73da456d9c40b98'
TOKEN = re.compile(r'\(\*|\*\)|"|\.(?=\s|\(\*|$)')
HEAD = re.compile(r'^(?:#\[[^]]*\]\s*|(?:Local|Global|Polymorphic|Monomorphic|Program|Time|Private|Cumulative|NonCumulative|Canonical|Export)\s+)*'
                  r'(Theorem|Lemma|Corollary|Remark|Fact|Proposition|Example|Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Variant|Record|Structure|Class|Instance|Axioms?|Conjectures?|Parameters?|Variables?|Hypothes[ie]s|Context|Let|Scheme|Goal|Next Obligation|Module|Section|Notation|Ltac|Function|Equations|Admitted|Abort|Print Assumptions|(?:From \S+ )?Require|Import|Include)\b(.*)', re.S)


def commands(source):
    depth = 0
    quoted = False
    clean = list(source)
    start = 0
    for token in TOKEN.finditer(source):
        t = token.group()
        if quoted:
            quoted = t != '"'
        elif t == '(*':
            if depth == 0:
                comment = token.start()
            depth += 1
        elif depth:
            if t == '*)':
                depth -= 1
                if not depth:
                    clean[comment:token.end()] = ' ' * (token.end() - comment)
        elif t == '"':
            quoted = True
        elif t == '.':
            raw = ''.join(clean[start:token.start()])
            if raw.strip():
                yield token.start() - len(raw.lstrip()), token.end(), ' '.join(raw.split())
            start = token.end()
    if depth or quoted:
        raise ValueError('unterminated comment or string')


def scan(path):
    data = (ROOT / path).read_bytes()
    source = data.decode('utf-8-sig')
    rows = []
    for start, end, cmd in commands(source):
        m = HEAD.match(cmd)
        if m:
            kind, rest = m.groups()
            rest = rest.strip()
            label = rest if 'Require' in kind or kind in ('Import','Include','Print Assumptions') else re.split(r'[\s:({]', rest)[0]
            rows.append([start, end, kind, label])
    return dict(path=path, sha256=hashlib.sha256(data).hexdigest(), commands=rows)


def inventory():
    paths = subprocess.check_output(['git','ls-files','-z','*.v'],cwd=ROOT).decode().split('\0')
    files = [scan(p) for p in paths if p]
    counts = collections.Counter(row[2] for f in files for row in f['commands'])
    return dict(base=BASE, evidence='lexical only', fields=['char_start','char_end_exclusive','kind','label'], counts=counts, files=files)


if __name__ == '__main__':
    out = ROOT / 'migration' / 'sources.json'
    result = inventory()
    encoded = json.dumps(result, sort_keys=True, separators=(',',':')) + '\n'
    if sys.argv[1:] == ['--write']:
        out.write_text(encoded)
    elif sys.argv[1:] or out.read_text() != encoded:
        sys.exit('source inventory mismatch or invalid arguments')
    print(len(result['files']), 'sources,', sum(result['counts'].values()), 'lexical records')
