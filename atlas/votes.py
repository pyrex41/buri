"""Feed repeated, stale and distinct acknowledgments to every generated voter."""
import json,subprocess
from pathlib import Path

def exercise(build):
    path=Path('build')/build
    plan=json.loads((path/'plan.json').read_text())
    members=plan['members']
    needed=len(members)//2
    assert plan['majority']==needed+1
    with subprocess.Popen([path/'out/reducer'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        for i in members:
            def step(m):
                p.stdin.write((json.dumps([i,m],separators=(',',':'))+'\n').encode())
                p.stdin.flush()
                return json.loads(p.stdout.readline().replace(b' ',b','))
            peers=[j for j in members if i!=j]
            zero=[0]*len(peers)
            assert step([10,[0,0,0,0,0,[],0],zero])==[1]
            assert step([0])[0][2]==1
            for j in peers[:needed-1]:
                for _ in range(4):
                    assert step([3,1,j])[0][2]==1
            # Campaign again. The old votes must not carry across terms.
            assert step([0])[3]==zero
            for j in peers:
                assert step([3,1,j])[0][2]==1
            for j in reversed(peers[-needed:]):
                header,_,_,marks,_=step([3,2,j])
            assert header==[2,i,2,i,1,0] and marks==zero
            assert step([6,[1,42,7]])[0][-2:]==[2,0]
            for j in peers[:needed-1]:
                for _ in range(4):
                    assert step([5,2,j,2])[0][-1]==0
                # Out-of-order ack cannot reduce match.
                assert step([5,2,j,1])[3][peers.index(j)]==2
            j=peers[-1]
            assert step([5,2,j,1])[0][-1]==1
            assert step([5,2,j,2])[0][-1]==2
            assert step([7,3,j])[3]==zero
    assert p.returncode==0
    print("PASS",build,len(members),"identities, term reset, distinct votes and quorum index")

if __name__=='__main__':
    for name in ('fast','five','seven'): exercise(name)
