"""Independent replay of the additional graphs from classified source to KL."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[1]
sys.path[1:1]=[str(root/d) for d in ('proof','witness','allocation')]
from check import one,validate
out=Path('out')
online=one(root/'results/v4/out/online.core' if (root/'results').exists() else out/'online.core')
cases = [('mixed',40)] if '--mixed' in sys.argv else [('saved',40),('nested',40)]
if "--folded" in sys.argv: cases = [("folded",40)]
if "--forward" in sys.argv: cases = [("forward",40)]
if "--projected" in sys.argv: cases = [("projected",40)]
if "--boundary" in sys.argv: cases = [("policy",40),("routing",40)]
for name,static in cases:
    src=one(out/f'{name}.core')
    validate(online,src,out/(name+'-compiler'),name+'.comp',evidence=True,allocation=4)
    validate(src,static,out/name,name+'.dst',evidence=True,allocation=4)
