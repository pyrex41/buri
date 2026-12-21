"""Serial, committed RPCs on fresh 3-member TCP clusters. One common client."""
from pathlib import Path
import runpy,os,sys,time,statistics,json,tempfile,random,itertools,math,platform
ROOT=Path(__file__).resolve().parent
def percentile(xs,p):
    return round(sorted(xs)[math.ceil(len(xs)*p)-1],4)
def traffic():
    return int(next(x for x in Path('/proc/net/dev').read_text().splitlines() if 'lo:' in x).split()[9])
def disk(ps):
    return sum(int(line.split()[1]) for p in ps.values() for line in
               Path(f'/proc/{p.pid}/io').read_text().splitlines() if line.startswith('write_bytes:'))
def run(label,idx,n,port):
    path=ROOT/('base' if label=='base' else 'build/'+label)
    kv=runpy.run_path(str(path/'raft/kv'))
    rpc=kv['rpc']; wait=kv['wait']
    with tempfile.TemporaryDirectory(dir=ROOT) as d, kv['Cluster'](port,d) as cluster:
        try:
            leader=wait(lambda:kv['leader'](port))
            def converged():
                h=[rpc(port,i,[4]) for i in [1,2,3]]
                return h[0][2] and all(x[0]==h[0][0] and x[2:]==h[0][2:] and x[4]==x[2] for x in h)
            wait(converged)
            seed=random.Random(814+idx)
            model={}
            workload=[]
            for i in range(n+16):
                k=seed.randrange(32)
                op=1 if i<16 or i%10<6 else 3 if i%10<9 else 2
                v=seed.randrange(1000000) if op==1 else 0
                if op==1: model[k]=v
                if op==2: model.pop(k,None)
                workload.append(([1,op,k,v],[1,int(k in model),model.get(k,0)]))
            def run_one(req,expect):
                t=time.perf_counter_ns()
                a,term,i=rpc(port,leader,req)
                assert a==1
                while True:
                    r=rpc(port,leader,[2,term,i])
                    if r==expect: return (time.perf_counter_ns()-t)/1e6
                    if r!=[0] or time.perf_counter_ns()-t>=5000000000: raise RuntimeError((r,expect,i,kv["status"](port)))
                    time.sleep(.00025)
            for row in workload[:16]: run_one(*row)
            wait(converged)
            tb=traffic(); db=disk(cluster.ps)
            t=time.perf_counter_ns()
            ms=[run_one(*row) for row in workload[16:]]
            seconds=(time.perf_counter_ns()-t)/1e9
            net=traffic()-tb
            writes=disk(cluster.ps)-db
            wait(converged)
            assert kv['leader'](port)==leader
            assert rpc(port,leader,[0])[5]==17+n
            retained=sum(f.stat().st_size for f in Path(d).glob('*/*') if f.is_file())
            return dict(build=label,trial=idx,ops=n,seconds=seconds,ops_s=round(n/seconds,2),
                        p50_ms=percentile(ms,.50),p95_ms=percentile(ms,.95),p99_ms=percentile(ms,.99),
                        first_ms=percentile(ms[:n//4],.5),last_ms=percentile(ms[-n//4:],.5),
                        loopback_tx=net,beam_write_bytes=writes,retained_bytes=retained,latency_ms=ms)
        except Exception:
            for f in Path(d).glob('*.log'): print(f.name,f.read_text()[-1000:],flush=True)
            raise

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 60
    reps=int(sys.argv[2]) if len(sys.argv)>2 else 6
    os.environ.pop('NOVA_PEERS',None)
    orders=list(itertools.permutations(['base' if n<=60 else 'buffered','compat','fast']))
    dest=ROOT/'results'/('short.jsonl' if n<=60 else 'long.jsonl')
    with dest.open('w') as f:
        for idx in range(reps):
            for label in orders[idx%6]:
                row=run(label,idx,n,21000+idx*60+orders[idx%6].index(label)*20)
                print(json.dumps(row),file=f,flush=True)
                print({k:v for k,v in row.items() if k!='latency_ms'},flush=True)
