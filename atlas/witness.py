"""Concretize both finite Maude witness prefixes on the three certified members."""
from replay import ids,Adapter,machine,ExitStack
from pathlib import Path
import re

def traces():
    for text in Path('results/maude.log').read_text().split('result ModelCheckResult: ')[1:]:
        rows=[]
        for state,rule in re.findall(r"\{net\((.*?)\),'(\w+)\}",''.join(text.split())):
            nodes={}
            for row in re.findall(r'node\((.*?)\)',state):
                i,t,v,r,l,c,p=row.split(',')
                nodes[int(i)]=(int(t),int(v),['follower','candidate','leader'].index(r),
                               l,c,p=='true')
            assert len(nodes)==3
            rows.append((nodes,rule))
        yield rows

def project(state):
    t,v,r,_,n,log,c=state
    assert all(entry[1:]==[0,0,0] for entry in log)
    x=''.join(str(item[0]) for item in reversed(log))
    return t,v,r,x or '0',x[:c] or '0'

def witness(rows,step):
    states={i:[0,0,0,0,0,[],0] for i in ids}
    waiting={}
    def deliver(i,msg):
        states[i],effects=step([i,states[i],msg])
        return [m for kind,*rest in effects if kind==1 for dest,m in [rest]]
    for (old,rule),(new,_) in zip(rows,rows[1:]):
        delta=[i for i in ids if old[i]!=new[i]]
        if rule in ('grant','replicate'):
            src,=[i for i in delta if new[i][-1] and not old[i][-1]]
            t,_,_,_,n,log,c=states[src]
            changed=[i for i in delta if i!=src]
            dst=changed[0] if changed else next(i for i in ids if i!=src and states[i][0]==t and states[i][5]==log and states[i][6]==c)
            msg=[2,t,src,n,log[0][0] if n else 0] if rule=='grant' else [4,t,src,n,log,c]
            reply,=deliver(dst,msg)
            assert reply[:3]==[3 if rule=='grant' else 5,t,dst]
            waiting[src]=reply
        elif rule=='restart':
            if delta:
                i,=delta
                states[i][2:4]=[0,0]
                step.reset(i)
                waiting.pop(i,None)
        else:
            i,=delta
            if rule=='observe':
                t=new[i][0]
                deliver(i,[7,t,next(j for j in ids if states[j][0]==t)])
            elif rule=='timeout': deliver(i,[0])
            elif rule in ('elect1','elect2','commit'): deliver(i,waiting.pop(i))
            elif rule=='drop': waiting.pop(i)
            else: raise ValueError(rule)
        for j in ids:
            assert project(states[j])==new[j][:5],(rule,j,states[j],new[j])
    return len(rows)-1

with ExitStack() as stack:
    ports={i:machine(stack,'build/fast/out/reducer') for i in ids}
    sizes=[witness(rows,Adapter(ports)) for rows in traces()]
    assert len(sizes)==2 and min(sizes)>5
    print('PASS Maude witness prefixes on generated reducers',sizes)
