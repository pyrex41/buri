"""Check the finite Shen transition relation against Maude's actual search graph."""
from collections import Counter
from contextlib import ExitStack
from functools import lru_cache
from itertools import product
from pathlib import Path
import os,re,subprocess
from replay import machine

def graph():
    script=Path('model/raft.maude').read_text()+"""
search start =>* X:State such that X:State |= agreement = false .
show search graph .
quit
"""
    text=subprocess.run([os.getenv("MAUDE",".tools/maude/maude"),"-no-banner","-no-advise"],
        input=script,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True,timeout=120).stdout
    assert 'Warning:' not in text and 'No solution.' in text
    states=[]
    arcs=[]
    for part in re.split(r'(?m)^state ',text)[1:]:
        term,*edges=part.split('\narc ')
        index,raw=term.split(', State:')
        assert int(index)==len(states)
        raw=''.join(raw.split())
        nodes=[]
        for row in re.findall(r'node\(([^)]*)\)',raw):
            i,t,v,r,x,c,p=row.split(',')
            nodes.append((int(i),int(t),int(v),('follower','candidate','leader').index(r),
                          int(x),int(c),p=='true'))
        nodes.sort()
        assert [n[0] for n in nodes]==[1,2,3]
        history=tuple(map(int,raw.rsplit(')',2)[1][1:].split(',')))
        assert len(history)==4
        states.append((tuple(nodes),history))
        arcs.append({int(edge.split()[3]) for edge in edges})
    assert len(set(states))==len(states)==int(re.search(r'states: (\d+)',text)[1])
    return states,arcs

def log(x):
    return [[int(t),0,0,0] for t in reversed(str(x))] if x else []

def encode(entries):
    assert all(e[1:]==[0,0,0] for e in entries)
    return int(''.join(str(e[0]) for e in reversed(entries)) or 0)

def abstract(i,s,p):
    t,v,r,h,n,l,c=s
    assert len(l)==n and 0<=c<=n
    return i,t,v,r,encode(l),encode(l[n-c:]),p

def hidden(i,r,n,committed):
    hints=range(4) if r==0 else [i if r==2 else 0]
    marks=tuple(product([0,n],repeat=2)) if r==2 and committed==n else [(0,0)]
    return product(hints,marks)

@lru_cache(None)
def step(node,msg):
    i,t,v,r,x,c,p=node
    entries=log(x)
    n=len(entries)
    committed=len(log(c))
    outcomes=set()
    for h,marks in hidden(i,r,n,committed):
        state=[t,v,r,h,n,entries,committed]
        assert port([i,[10,state,list(marks)]])==[1]
        event=list(msg)
        if msg[0]==4: event[4]=log(msg[4])
        if msg[0]==-1:
            # Restart rehydrates only the durable fields.
            ns=[t,v,0,0,n,entries,committed]
            assert port([i,[10,ns,[0,0]]])==[1]
            assert port([i,[1]])==[[t,v,0,0,n,committed],n,[],[0,0],[]]
            effects=[]
        else:
            header,k,added,m,effects=port([i,event])
            ns=header[:5]+[added+entries[n-k:]]+[header[-1]]
            assert (header[3],tuple(m)) in hidden(i,header[2],header[4],header[5]),(node,msg,header,m)
        pending=p and ns[0]==t and ns[2]==r and msg[0] not in (3,5)
        sent=[e for e in effects if e[0]==1]
        if sent:
            assert len(sent)==1
            _,dst,payload=sent[0]
            nt,_,nr,_,size,l,nc=ns
            if nr==1: assert (dst,payload)==(0,[2,nt,i,size,l[0][0] if size else 0])
            elif nr==2: assert (dst,payload)==(0,[4,nt,i,size,[],nc])
            else:
                assert dst==msg[2]
                assert payload==([3,nt,i] if msg[0]==2 else [5,nt,i,msg[3]])
        elif msg[0] in (0,1,3,4): raise ValueError(('missing send',node,msg))
        outcomes.add((abstract(i,ns,pending),bool(sent)))
        counts['concrete']+=1
    assert len(outcomes)==1,(node,msg,outcomes)
    return outcomes.pop()

def successors(nodes,history):
    for i,node in enumerate(nodes):
        ident,t,v,r,x,c,p=node
        def update(event,label,sender=None):
            new,sent=step(node,event)
            changed=list(nodes)
            changed[i]=new
            a,b,h,k=history
            if sender is not None and sent:
                changed[sender]=nodes[sender][:-1]+(True,)
            if new[3]==2 and r!=2:
                if t==1: a=ident if a in (0,ident) else 9
                else: b,h=(ident if b in (0,ident) else 9),new[4]
            if new[5]!=c and new[3]==2:
                now=new[5]
                if not k or str(now).startswith(str(k)): k=now
                elif not str(k).startswith(str(now)): k=9
            counts[label]+=1
            return tuple(changed),(a,b,h,k)
        yield update((-1,),'restart')
        if t<2 and r!=2: yield update((0,),'timeout')
        if r==2: yield update((1,),'heartbeat')
        if p:
            yield nodes[:i]+(node[:-1]+(False,),)+nodes[i+1:],history
            counts['drop']+=1
        for j,(src,u,w,s,y,d,q) in enumerate(nodes):
            if i==j: continue
            if p:
                assert r in (1,2)
                if r==1: yield update((3,t,src),'elect')
                else: yield update((5,t,src,len(log(x))),'commit')
            if u>t: yield update((7,u,src),'observe')
            if u!=t: continue
            if s==1: yield update((2,t,src,len(log(y)),y%10),'vote',j)
            if s==2: yield update((4,t,src,len(log(y)),y,len(log(d)),0,0),'append',j)

def check():
    states,arcs=graph()
    assert states[0]==(tuple((i,0,0,0,0,0,False) for i in (1,2,3)),(0,0,0,0))
    for index,current in enumerate(states):
        concrete=set(successors(*current))
        expected={states[j] for j in arcs[index]}
        if concrete-{current}!=expected-{current}:
            raise ValueError((index,current,'extra',concrete-expected-{current},'missing',expected-concrete-{current}))
    print('PASS finite successor equality modulo stutter',len(states),'states',sum(map(len,arcs)),'Maude arcs')
    print('event instances',sum(counts.values())-counts['concrete'],dict(counts),'cached local inputs',step.cache_info().currsize)

if __name__=='__main__':
    counts=Counter()
    with ExitStack() as stack:
        port=machine(stack,'build/fast/out/reducer')
        check()
