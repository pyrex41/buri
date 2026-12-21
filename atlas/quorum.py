"""Live five-voter conflict, torn tail recovery and quorum test."""
from pathlib import Path
import runpy, tempfile, random, time
k=runpy.run_path("build/five/raft/kv")
members=k["MEMBERS"]
assert members==(1,2,3,4,5)
b=random.randint(24000,30000)
wait=k["wait"]
def rpc(i,m): return k["rpc"](b,i,m)
def stable():
    states=[rpc(i,[4])[2:] for i in members]
    n,log,c=states[0]
    return n and n==c and all(s==states[0] for s in states)
def elect(): return wait(lambda:k["leader"](b))
def request(*a): return k["request"](b,*a)
with tempfile.TemporaryDirectory() as d,k["Cluster"](b,d) as cluster:
    old=elect()
    assert request(1,12,44)==44
    wait(stable)
    other,*majority=[i for i in members if i!=old]
    for i in majority: cluster.stop(i)
    ok,t,n=rpc(old,[1,1,12,999])
    assert ok==1
    wait(lambda:rpc(other,[0])[5]==n)
    time.sleep(.65)
    assert rpc(old,[2,t,n])==[0]
    assert rpc(other,[0])[6]<n
    print('PASS 2/5 cannot commit after repeated acknowledgements',t,n)
    for i in (old,other): cluster.stop(i)
    for i in majority: cluster.start(i)
    assert elect() in majority
    assert request(1,12,77)==77
    for i in (old,other): cluster.start(i)
    wait(stable)
    assert rpc(old,[2,t,n])==[-1]
    print('PASS 3/5 committed and repaired both divergent logs')
    for i in members:
        cluster.stop(i)
        with (Path(d)/str(i)/'journal').open('ab') as f:
            f.write(b'\x00\x01')
    for i in members: cluster.start(i)
    elect()
    assert request(3,12)==77
    wait(stable)
    print('PASS all five replayed WAL with torn tails',k["status"](b))
