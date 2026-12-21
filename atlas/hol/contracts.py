"""Run the same inputs through Shen/JIT and the HOL evaluator."""
from deep import Reader,data,parse
from pathlib import Path
import subprocess,os
cases=[
 ('escaped','(let f (let x 20 (lambda y (+ x y))) (let x 90 (f 22)))',42),
 ('shadow','((lambda x ((lambda x x) 9)) 2)',9),
 ('curried','((lambda x (lambda y (+ x y))) 2 3)',5),
 ('thunk','(let x 11 (let f (freeze x) (let x 22 (f))))',11),
 ('fresh','(let f (lambda x (lambda y (+ x y))) (= (f 1) (f 1)))','false'),
 ('shared','(let f (lambda x (lambda y y)) (= (f 1) (f 1)))','true'),
 ('alias','(let f (lambda x x) (= f f))','true'),
 ('horder','((lambda f (f 9)) (lambda x (* x 7)))',63),
 ('stored','(let xs (cons (lambda x (+ x 1)) ()) ((hd xs) 6))',7),
 ('thunkArity','(trap-error ((freeze 11) 9) (lambda e 4))',4),
 ('badFun','(trap-error (let f 3 (f 5)) (lambda e 8))',8),
 ('boolGuard','(trap-error (if 3 1 0) (lambda e 4))',4),
 ('pairFault','(trap-error (hd ()) (lambda e 2))',2),
 ('raise','(trap-error (simple-error "err") (lambda e 4))',4),
 ('dead','(if false (hd ()) 15)',15),
 ('global','(do (set deep.cell 44) (value deep.cell))',44),
 ('argOrder','((lambda x (lambda y y)) (set deep.cell 12) (value deep.cell))',12),
 ('trapState','(trap-error (do (set deep.cell 7) (hd ())) (lambda e (value deep.cell)))',7),
 ('maximum','(+ 2305843009213693950 1)',2305843009213693951),
 ('minimum','(- -2305843009213693951 1)',-2305843009213693952),
 ('overflow','(trap-error (+ 2305843009213693951 1) (lambda e 11))',11),
 ('underflow','(trap-error (- (- -2305843009213693951 1) 1) (lambda e 12))',12),
 ('product','(trap-error (* (- -2305843009213693951 1) -1) (lambda e 13))',13),
]
root=Path('hol/build')
forms=[]; goals=[]
for name,code,expected in cases:
    form,=parse(code)
    body=Reader('kl',{}).expr(form,set())
    goals.append(f'observeK (evalK [] 28 [] {body} initial) = ([],OK {data(expected)})')
    forms.append(f'(output "CASE {name} ~R~%" (eval-kl {code.replace("(","[").replace(")","]")}))')
(root/'contracts.shen').write_text('\n'.join(forms)+'\n')
(root/'cases').write_text('\n'.join(goals)+'\n')
if os.environ.get('LIVE')=='1':
    jit=Path(os.environ.get('JIT_ROOT','.tools/shen-jit'))/'build/shen-jit'
    r=subprocess.run([jit,'eval','-l',root/'contracts.shen'],text=True,capture_output=True)
    got=[x for x in r.stdout.splitlines() if x.startswith('CASE ')]
    if r.returncode or got!=[f'CASE {n} {e}' for n,_,e in cases]:
        raise RuntimeError((r.stderr,got))
    print('PASS live Shen/JIT',len(got),'contracts')
