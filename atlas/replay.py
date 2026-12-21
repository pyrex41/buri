"""Drive both real binaries. The scheduler only supplies events and checks invariants."""
from contextlib import ExitStack
import json,random,subprocess,sys
from pathlib import Path

ids=(1,2,3)
def machine(stack,name):
    p=stack.enter_context(subprocess.Popen([name],stdin=subprocess.PIPE,stdout=subprocess.PIPE))
    def step(x):
        p.stdin.write((json.dumps(x,separators=(',',':'))+'\n').encode())
        p.stdin.flush()
        reply=p.stdout.readline()
        if not reply: raise RuntimeError(name+' exited')
        return json.loads(reply.replace(b' ',b','))
    return step

def schedule(seed,steps,fast,baseline):
    rng=random.Random(seed)
    states={i:[0,0,0,0,0,[],0] for i in ids}
    leaders={}
    committed=[]
    queue=[]
    trace=[]
    crashes=0
    for t in range(steps):
        i=rng.choice(ids)
        r=rng.randrange(100)
        if r<60 and queue:
            pos=rng.randrange(len(queue))
            i,event=queue[pos]
            if rng.random()<.82: queue.pop(pos)
        elif r<64:
            event=[0]
        elif r<67:
            s=states[i]
            s[2]=s[3]=0
            fast.reset(i)
            trace.append([i,"restart"])
            crashes+=1
            continue
        else:
            active=[j for j in ids if states[j][2]==2]
            if active and rng.random()<.9: i=rng.choice(active)
            if states[i][2]!=2:
                event=[0] if rng.random()<.2 else [1]
            elif rng.random()<.65:
                event=[1]
            else:
                event=[6,[rng.randint(1,3),rng.randrange(10),rng.randrange(300)]]
        old=states[i]
        args=[i,old,event]
        trace.append([i,event])
        try:
            new,effects=fast(args)
            assert [new,effects]==baseline(args), "translation mismatch"
            term,vote,role,leader,n,log,c=new
            assert term>=old[0] and old[6]<=c<=n==len(log)
            if term==old[0] and old[1]: assert vote==old[1], "two votes"
            if role==2:
                assert leader==i and leaders.setdefault(term,i)==i,"two leaders"
                if old[2]!=2 or old[0]!=term:
                    assert list(reversed(log))[:len(committed)]==committed,"missing commit"
            prefix=list(reversed(log))[:c]
            m=min(len(committed),c)
            assert prefix[:m]==committed[:m], "commit conflict"
            if c>len(committed): committed=prefix
            if old[2]==2 and role==2 and term==old[0]:
                assert not old[4] or log[-old[4]:]==old[5], "leader log rewrite"
            durable=False
            for effect in effects:
                if effect[0]==2:
                    assert effect[1:]==[term,vote,n,log,c]
                    durable=True
                if effect[0]!=1: continue
                _,dest,msg=effect
                if msg[0] in (2,3,5): assert durable, "RPC before save intent"
                assert msg[1]==term and msg[2]==i
                for j in ids:
                    if j!=i and dest in (0,j) and rng.random()>.15:
                        queue.append((j,msg))
            states[i]=new
        except Exception:
            Path('out/failing-trace.json').write_text(json.dumps([seed,trace]))
            raise
    return len(committed),len(leaders),crashes

class Adapter:
    """Expand compact effect references before comparing against Nova."""
    def __init__(self,ports):
        self.ports=ports
        self.live=set()
    def reset(self,i):
        self.live.discard(i)
    def __call__(self,args):
        i,state,msg=args
        port=self.ports[i]
        if i not in self.live:
            assert port([i,[10,state,[0,0]]])==[1]
            self.live.add(i)
        if msg[0]==4:
            # Use the largest shared prefix for this delivery.
            k=0
            for a,b in zip(reversed(state[5]),reversed(msg[4])):
                if a!=b: break
                k+=1
            msg=msg[:4]+[msg[4][:msg[3]-k],msg[5],k,state[5][-k][0] if k else 0]
        header,keep,delta,marks,effects=port([i,msg])
        t,v,r,l,n,c=header
        log=delta+state[5][state[4]-keep:]
        for e in effects:
            if e==[2]: e.extend([t,v,n,log,c])
            elif e[0]==1 and e[2][0]==4:
                assert e[2][4]==[]
                e[2][4]=log
        return [[t,v,r,l,n,log,c],effects]

if __name__=="__main__":
    with ExitStack() as stack:
        ref=machine(stack,"base/out/reducer")
        ports={i:machine(stack,"build/fast/out/reducer") for i in ids}
        steps=500
        seeds=range(40)
        rows=[schedule(s,steps,Adapter(ports),ref) for s in seeds]
        commits,elections,crashes=map(sum,zip(*rows))
        assert commits>30 and elections>40
        print("PASS",len(seeds)*steps,"events,",len(seeds)*steps-crashes,"differential transitions,",crashes,
              "restarts,",elections,"leaders,",commits,"committed entries incl no-ops")
