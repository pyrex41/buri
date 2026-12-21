"""Extract only proof steps. HOL supplies the goal and every inference rule."""
from pathlib import Path
import sys
rules = {
    '((matches (product X Z) (duo Y W)) <-- (matches X Y) (matches Z W))': 'pair',
    '((matches (exact X) X) <--)': 'exact',
    '((matches wild X) <--)': 'wild',
}
steps=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    line=line.lstrip('| ')
    if line.startswith('> ') and line not in ('> revsk','> hypdisj'):
        steps.append(rules[line[2:]])
if not steps:
    raise ValueError('no inference steps')
Path(sys.argv[2]).write_text(' '.join(steps)+'\n')
