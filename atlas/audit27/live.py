"""Run from the Atlas root. A finite search for discrepancies on the open cases."""
from pathlib import Path
import os,sys,subprocess,tempfile
root=Path.cwd()
sys.path[:0]=[str(root/d) for d in ('proof','witness','allocation')]
from check import one, validate
jit=Path(os.environ.get('JIT_ROOT','.tools/shen-jit')).resolve()/'build/shen-jit'
(root/"hol/build").mkdir(parents=True,exist_ok=True)
wd=Path(tempfile.mkdtemp(dir=root/'hol/build'))
out=wd/'out'
out.mkdir()
tests=[]
for op in ('hd','tl','cons?','number?'):
 for x in ('[q [1 2]]','[if [q false] [q [3 4]] [q [1 2]]]','[cons s [q [2]]]'):
  tests.append((op,f'[[main [s x] [{op} {x}]]]'))
for op in ('cons','<','=','+','-','*'):
 for x in ('s','[if [q false] [q 91] s]','[+ s [q 1]]','[hd [cons s [q []]]]'):
  tests.append((op,f'[[main [s x] [{op} {x} [q 3]]]]'))
for op in ('hd','tl','cons?'):
 for arg in ('[cons s x]','[cons x s]','[cons [cons s x] x]'):
  tests.append(('view-'+op,f'[[main [s x] [call f {arg}]] [f [a] [{op} a]]]'))
tests.extend([('nested-view','[[main [s x] [call f [cons [cons s x] x]]] [f [a] [hd [hd a]]]]'),
 ('prune','[[main [s x] [call f s [lambda y [+ s y]] x]] [f [a b c] [apply b c]]]'),
 ('shared','[[main [s x] [apply [lambda y [+ y [q 1]]] x]]]'),
 ('shadow','[[main [s x] [apply [lambda s [+ s x]] [q 2]]]]')])
names='n.list n.expand n.def n.unique n.arity n.valid-all n.valid n.well n.free-in n.free-args n.captures n.site-name n.site-body alloc.walk alloc.args alloc.defs alloc.source alloc.marker alloc.lower'.split()
src=['(set n.*serial* 500000)','(alloc.boot)', '(write-to-file "registered.kl" (make-string "~R~%" ['+' '.join('(ps '+n+')' for n in names)+']))']
for j,(kind,p) in enumerate(tests):
 stem='t'+str(j)
 src.append(f'''(let Program {p} Core (alloc.source Program)
 _ (write-to-file "out/{stem}.core" (make-string "~R~%" Core))
 _ (n.install (n.source Program) main src{j} "out/orig{j}")
 _ (alloc.build (nova.sc Core 7) dst{j} "{stem}" false)
 _ (map (/. D (if (= (eval-kl [src{j} 7 D]) (eval-kl [dst{j} D])) ok (simple-error "mismatch {stem}"))) [0 2 19])
 (output "PASS {stem} {kind}~%"))''')
(wd/'tests.shen').write_text('\n'.join(src)+'\n')
files='base/syntax.shen base/emit.shen base/stages.shen proof/stages.shen base/online.shen v4/ir.shen base/effects.shen'.split()
cmd=[jit,'eval',*[item for f in files for item in ('-l',root/f)],'-l',wd/'tests.shen']
log=subprocess.run(cmd,cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(wd/'log').write_text(log.stdout)
print(wd)
if log.returncode or sum(line.startswith('PASS t') for line in log.stdout.splitlines())!=len(tests):sys.exit(log.stdout[-900:])
body=(wd/"registered.kl").read_text()
if __import__("re").findall(r"\(defun ([^ ]+)",body)!=names:raise ValueError("registration mismatch")
print("PASS",len(names),"registered KLambda definitions captured")
for j,(kind,_) in enumerate(tests):
 name='t'+str(j)
 validate(one(out/(name+'.core')),7,out/name,'dst'+str(j),evidence=True,allocation=4)
 print(name,kind,one(out/(name+'.ir'))[1][-1][-1])
subprocess.run([sys.executable,'contracts/rows.py',*sorted(out.glob('*.rows'))],check=True)
print('PASS',len(tests),'programs',3*len(tests),'comparisons')
