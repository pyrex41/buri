"""Triangulate actual generated Shen transitions, both Lean semantics and Maude."""
import subprocess, os, json, sys, re, random
from pathlib import Path
from contextlib import ExitStack
from collections import Counter
sys.path.insert(0,str(Path.cwd()))
from replay import machine
rng=random.Random(81359)

def entries(l):
    return [[t,cmd] for t,*cmd in l]
def node(state,ps,marks):
    t,v,r,h,n,l,c=state
    assert n==len(l) and len(ps)==len(marks)
    return dict(t=t,v=v,r=r,leader=h,log=entries(l),c=c,marks=list(zip(ps,marks)))
def event(m):
    tag=m[0]
    if tag==0: return 'timeout'
    if tag==1: return 'beat'
    if tag==10: return 'crash'
    if tag==6: return dict(client=dict(cmd=m[1]))
    d=dict(t=m[1],src=m[2])
    if tag==2: d.update(n=m[3],last=m[4])
    if tag==4: d.update(log=entries(m[4]),c=m[5])
    if tag==5: d.update(index=m[3])
    return { {2:'vote',3:'grant',4:'append',5:'ack',7:'notice'}[tag]:d }
def case(port,size,i,state,marks,m):
    peers=[j for j in range(1,size+1) if j!=i]
    state0=node(state,peers,marks)
    assert port([i,[10,state,marks]])==[1]
    if m==[10]:
        t,v,_,_,n,l,c=state
        state=[t,v,0,0,n,l,c]
        marks=[0]*(size-1)
        assert port([i,[10,state,marks]])==[1]
        assert port([i,[1]])==[[t,v,0,0,n,c],n,[],marks,[]]
        sends=[]
    else:
        header,k,added,marks,fx=port([i,m+[0,0] if m[0]==4 else m])
        l=added+state[5][state[4]-k:]
        state=header[:5]+[l,header[-1]]
        sends=[]
        for effect in fx:
            if effect[0]!=1: continue
            _,dst,payload=effect
            if payload[0]==4: payload[4]=l
            sends.append([dst,event(payload)])
    tests.append(dict(id=i,k=size//2-1,state=state0,event=event(m),
                      expected=[node(state,peers,marks),sends]))
    coverage[m[0]]+=1
    return state,marks

tests=[]
coverage=Counter()
with ExitStack() as stack:
    for size,build in [(3,'fast'),(5,'five'),(7,'seven')]:
        port=machine(stack,f'build/{build}/out/reducer')
        for i in range(1,size+1):
            peers=[j for j in range(1,size+1) if j!=i]
            state=[0,0,0,0,0,[],0]
            marks=[0]*(size-1)
            def go(m):
                global state,marks
                state,marks=case(port,size,i,state,marks,m)
            for term in range(1,8):
                go([0])
                for j in peers[:size//2]:
                    go([3,term,j])
                assert state[2]==2
                go([6,[1,term,term+2]])
                for j in reversed(peers):
                    go([5,term,j,state[4]])
                go([1]);go([10])
            for _ in range(135):
                t=rng.choice([1,4,13,74521])
                n=rng.randrange(19)
                l=[[t,1,4,a] for a in reversed(range(n))]
                r=rng.randrange(3)
                h=i if r==2 else 0
                j=rng.choice(peers)
                c=rng.randint(0,n)
                state=[t,i if r else rng.choice([j,0,i]),r,h,n,l,c]
                marks=[rng.randint(0,n if r==2 else r) if r else 0 for _ in peers]
                u=t+rng.choice([-1,0,0,0,1])
                pos=rng.randint(0,n)
                incoming=rng.choice([l[pos:],[[u,2,7,0]]+l[:],[[t,1,9,0]]+l[n-c:]])
                go(rng.choice([[0],[1],[6,[rng.randint(1,3),2,9]],[7,u,j],
                  [2,u,j,n+1,u],[3,u,j],[5,u,j,pos],[4,u,j,len(incoming),incoming,0]]))
data=''.join(json.dumps(t,separators=(',',':'))+'\n' for t in tests)
lean=subprocess.run(['lean','--run','Bridge.lean'],cwd='verified/lean',text=True,input=data,
                    stdout=subprocess.PIPE,stderr=subprocess.PIPE)
if lean.returncode: raise RuntimeError((lean.stderr[:1300],lean.stdout[-400:]))
queries=lean.stdout.splitlines()
assert len(queries)==len(tests)
maude=subprocess.run([os.getenv('MAUDE','.tools/maude/maude'),'-no-banner','-no-advise'],
    input=Path('verified/atlas.maude').read_text()+'\n'+lean.stdout+'quit\n',
    text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True,timeout=150).stdout
if 'Warning:' in maude: raise ValueError(maude[:700])
answers=re.findall(r'result Bool: (\w+)',maude)
assert len(answers)==len(tests), (maude[:500],len(answers))
for q,a in zip(queries,answers):
    if a!='true': raise ValueError(q)
print('PASS Shen -> Lean concrete -> Lean abstract -> Maude',len(queries),'cases',dict(coverage))
