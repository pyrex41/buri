"""Generate only from the HOL audit of the pinned target. No promotion of targets."""
import json, re, hashlib, sys
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parent
manifest=root/'manifest/v14/targets.json'
target=json.loads(manifest.read_bytes())['targets'][26]
assert target['id']==27 and target['theory'] is None
build=root/'hol/build'
log=(build/'audit27.log').read_text()
if 'PASS #27 conditional reduction;' not in log or re.search('Exception-|Static Errors|error:',log):
    raise ValueError('audit failed')
ops={19:'hd',20:'tl',37:'cons?',58:'number?',7:'cons',16:'<',17:'=',29:'+',62:'-',63:'*'}
rows=[]
for block in (build/'frontier27.txt').read_text().split('BEGIN\n')[1:]:
    pre,goal=block.removesuffix('END\n').split('\nGOAL ')
    pre=pre.removeprefix('PRE ').split('\nPRE ')
    run,=[x for x in pre if x.startswith('acalls ')]
    tag=int(re.search(r'\[Sym (\d+);',run)[1])
    kind='view' if 'Cell (Sym 38)' in run else 'fold'
    assert (kind=='view' and goal.startswith('lowerK')) or (kind=='fold' and 'probeE' in goal)
    rows.append(dict(id=f'{kind}-{tag}',operation=ops[tag],kind=kind,status='open',premises=pre,goal=goal.strip()))
assert {r['id'] for r in rows}=={f'fold-{t}' for t in ops}|{'view-19','view-20','view-37'} and len(rows)==13
ledger=dict(target=target,manifest_sha256=hashlib.sha256(manifest.read_bytes()).hexdigest(),
 result='HOL4 proved that the conjunction of the 13 universally closed obligations implies target 27. No converse claimed.',
 scope='Parsed publicO and specOnline. Actual Shen and backend execution are external correspondence questions.',
 obligations=rows)
blob=json.dumps(ledger,indent=2,ensure_ascii=False)+'\n'
saved=here/'obligations-27.json'
if '--record' in sys.argv:
    saved.write_text(blob)
    for f in ['frontier27.txt','conditional27.txt']:
        (here/'results'/f).write_bytes((build/f).read_bytes())
elif saved.read_text()!=blob:raise ValueError('obligation drift')
print('PASS 10 literal folds and 3 view operations remain open')
