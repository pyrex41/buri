from pathlib import Path
import runpy, tempfile, random, time
globals().update({k:v for k,v in runpy.run_path("raft/kv").items() if not k.startswith("__")})
b=random.randint(22000,43000)
def converged():
    hard=[rpc(b,i,[4]) for i in MEMBERS]
    return all(h[2:]==hard[0][2:] and h[2]==h[4] for h in hard) and hard[0][2]
def reducer_pid(beam):
    # Only consider children of this exact test VM.
    children={}
    for f in Path("/proc").glob("[0-9]*/stat"):
        try:
            pid,comm,state,parent,*_=f.read_text().split()
            children.setdefault(int(parent),[]).append((int(pid),comm))
        except (OSError,ValueError): pass
    for setup,comm in children.get(beam,[]):
        if comm=="(erl_child_setup)":
            for worker,name in children.get(setup,[]):
                if name=="(reducer)": return worker

def other(old):
    found=leader(b)
    return found if found!=old else None

with tempfile.TemporaryDirectory() as folder:
    try:
        with Cluster(b,folder) as c:
            first=wait(lambda:leader(b))
            print("elected", first, status(b),flush=True)
            assert request(b,1,12,44)==44
            assert request(b,3,12)==44
            assert request(b,1,"tenant:42","München 🌲")=="München 🌲"
            wait(converged)
            rpc(b,first,[3,True])
            ticket=rpc(b,first,[1,1,12,999])
            assert ticket[0]==1
            new=wait(lambda:other(first))
            assert request(b,1,12,55)==55
            assert rpc(b,first,[2,*ticket[1:]])==[0]
            print("minority uncommitted",ticket,"majority leader",new,flush=True)
            rpc(b,first,[3,False])
            wait(converged)
            assert rpc(b,first,[2,*ticket[1:]])==[-1]
            assert request(b,3,12)==55
            print("overwritten minority proposal, converged",wait(converged),flush=True)
            follower=next(i for i in MEMBERS if i!=leader(b))
            beam=c.ps[follower].pid
            worker=wait(lambda:reducer_pid(beam))
            os.kill(worker,signal.SIGKILL)
            wait(lambda:reducer_pid(beam) and reducer_pid(beam)!=worker)
            wait(converged)
            assert c.ps[follower].poll() is None
            print("OTP replaced failed Shen port in live VM",follower,flush=True)
            victim=leader(b)
            c.stop(victim)
            wait(lambda:other(victim))
            assert request(b,3,12)==55
            assert request(b,1,94,102)==102
            c.start(victim)
            wait(converged)
            assert request(b,2,12)==None
            assert request(b,3,12)==None
            print("leader kill, failover and catch-up",wait(converged),flush=True)
            for i in MEMBERS: c.stop(i)
            for i in MEMBERS: c.start(i)
            wait(lambda:leader(b))
            assert request(b,3,94)==102
            assert request(b,3,"tenant:42")=="München 🌲"
            assert request(b,3,12)==None
            for k in range(15):
                assert request(b,1,k,k*3)==k*3
            print("restart and further writes, converged",wait(converged),flush=True)
            assert all(p.poll() is None for p in c.ps.values())
            print("PASS raft",status(b))
    except Exception:
        for p in Path(folder).glob("*.log"): print(p.name,p.read_text()[-1800:])
        raise
