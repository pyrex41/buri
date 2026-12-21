"""Check the independent transition system and demand witnesses for broken rules."""
from pathlib import Path
import subprocess,re,os
root=Path(__file__).resolve().parent
out=root.parent/'results'
binary=os.getenv('MAUDE',str(root.parent/'.tools/maude/maude'))
src=(root/'raft.maude').read_text()
def run(name,model,queries,expected):
    r=subprocess.run([binary,'-no-banner','-no-advise'],input=model+'\n'+queries+'\nquit\n',
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True,timeout=120)
    log=r.stdout
    (out/(name+'.log')).write_text(log)
    answers=re.findall(r'^result \w+: (true|false|counterexample)',log,re.M)
    if 'Warning:' in log or answers!=expected: raise RuntimeError((name,answers,log[:200]))
    print('PASS',name,answers, re.findall(r'states: (\d+)',log))
    return log
log=run('maude',src,(root/'queries').read_text(),['true']*4+['counterexample']*2)
if 'No solution.' not in log: raise RuntimeError('safety search failed')
for name,guard,prop in [
    ('double-vote','((W == 0) or (W == I))','uniqueLeader'),
    ('stale-leader','/\\ fresh(X,Y)','complete'),
    ('volatile-vote','node(I,T,V,follower,X,C,false) .','uniqueLeader')]:
    assert src.count(guard)==1
    replacement={'double-vote':'true','stale-leader':'/\\ true',
                 'volatile-vote':'node(I,T,0,follower,X,C,false) .'}[name]
    run(name,src.replace(guard,replacement),'red modelCheck(start, [] '+prop+') .',['counterexample'])
delay=run('delayed',src+'\n'+(root/'delay.maude').read_text(),
          (root/'delay-queries').read_text(),['true'])
if 'No solution.' not in delay: raise RuntimeError('delayed agreement search failed')
