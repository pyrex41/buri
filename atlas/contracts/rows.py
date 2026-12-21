"""Recompute successful-result claims, dispatch paths and proof pairing."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"proof"))
from check import one, require

def claim(e):
    if isinstance(e,tuple) and e:
        if e[0]=="q" and len(e)==2: return e
        if e[0]=="cons" and len(e)==3: return ("shape",claim(e[1]),claim(e[2]))
    return "hole"

def edges(e):
    if not isinstance(e,tuple) or not e or e[0]=="q": return
    if e[0]=="closure":
        yield from edges(e[3])
        return
    children=e[1:]
    if e[0]=="edge":
        children=e[2]
        post=("q",())
        for x in reversed(children): post=("shape",claim(x),post)
        yield (e[1],post)
    for x in children: yield from edges(x)

def verify(path,ref=None):
    ref=ref or path
    key,rows=one(ref.with_suffix(".ir"))
    version,root,pfs=one(ref.with_suffix(".proof"))
    entry,issued=one(path)
    require(version=="atlas-v4" and root==key==entry,path)
    names={k for k,v,e in rows}
    require(key in names and len(names)==len(rows)==len(pfs)==len(issued),path)
    n=0
    for (k,v,e),c,r in zip(rows,pfs,issued,strict=True):
        es=tuple(edges(e))
        require((k,v,e,c,es)==r and all(j in names for j,_ in es), (path,n))
        n+=len(es)
    return len(rows),n

if sys.argv[1:]==["--archive"]:
    import json
    index=json.loads(Path("results/g/index.json").read_text())
    require(set(index)=={str(p) for p in Path("results/g").glob("*/*.rows")} and len(index)==55,"bundle index")
    counts=[verify(Path(p),Path(ref)) for p,ref in index.items()]
else:
    require(sys.argv[1:],"no artifacts")
    counts=[verify(Path(p)) for p in sys.argv[1:]]
print("PASS",len(counts),"bundles,",sum(a for a,b in counts),"paired rows,",sum(b for a,b in counts),"dispatch claims")
