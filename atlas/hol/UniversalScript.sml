open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory CoreReadTheory HeapTheory;
val _=new_theory "Universal";
(* A residual is an expression plus its original immutable function table.
   It has its own entry, so no fresh global name is required. *)
Definition stub_def:
 stub s = Named 2 (More (Quoted s) (More (Var 36) (Lit Nil)))
End
Definition residual_def:
 residual program s = Cell (pack (stub s)) program
End
Definition loadD_def:
 loadD d = (table (rightD d),readExp (SUC (datum_size (leftD d))) F (leftD d))
End
Definition runD_def:
 runD d x n w = evalK (FST (loadD d)) n [(36,x)] (SND (loadD d)) w
End
Theorem load_residual:
 loadD (residual p s) = (table p,stub s)
Proof
 ‘core F (stub s)’ by simp [stub_def,core_def] >>
 simp [loadD_def,residual_def,leftD_def,rightD_def,read_pack]
QED
Theorem args_stub:
 evalK p (SUC(SUC(SUC n))) [(36,x)] (More (Quoted s) (More (Var 36) (Lit Nil))) w =
 (OK (Cell s (Cell x Nil)),w)
Proof simp [evalK_def,nextK_def,ALOOKUP_def]
QED
Theorem exact_dispatch:
 runD (residual p s) x (SUC (SUC (SUC (SUC n)))) w =
 goK (table p) 2 [s;x] (SUC (SUC (SUC n))) w
Proof
 simp [runD_def,load_residual,stub_def,Once evalK_def] >>
 simp [args_stub,nextK_def,argsK_def,goK_def]
QED
Definition conform_def:
 conform p ⇔ ∃u v b. ALOOKUP (table p) 2 = SOME ([u;v],b)
End
Theorem dispatch_short:
 conform p ∧ n < 4 ⇒ runD (residual p s) x n w = (Timeout,w)
Proof
 Cases_on ‘n’ >> simp [runD_def,load_residual,stub_def,evalK_def] >>
 Cases_on ‘n'’ >> simp [evalK_def,nextK_def] >> Cases_on ‘n’ >> simp [evalK_def,nextK_def] >> Cases_on ‘n'’ >> simp [evalK_def,nextK_def]
QED
Definition mk_def:
 mk a b = Prim ConsK (More a (More b (Lit Nil)))
End
Definition bindBody_def:
 bindBody = mk
   (mk (Quoted (Sym 5))
    (mk (Quoted (Sym 2))
     (mk (mk (Quoted (Sym 8)) (mk (Var 113) (Quoted Nil)))
         (mk (Quoted (Sym 36)) (Quoted Nil)))))
   (Var 90)
End
Definition binder_def:
 binder : functions = [(2,[90;113],bindBody)]
End
Definition self_def:
 self = rawCode binder
End
Definition genD_def:
 genD = residual self self
End
Definition compilerD_def:
 compilerD p = residual self p
End
Theorem read_self:
 table self = binder
Proof
 ‘entries binder’ by simp [entries_def,binder_def,bindBody_def,mk_def,core_def] >>
 simp [self_def,raw_entry] >>
 simp [binder_def,bindBody_def,mk_def,labels_def,labelExp_def]
QED
(* Expand only the proof's depth witness, keeping the public bound numeric. *)
val bodyFuel = funpow 26 (fn t => mk_comb(“SUC”,t)) “n:num”;
Theorem bind_all:
 goK binder 2 [p;s] ^bodyFuel w = (OK (residual p s),w)
Proof EVAL_TAC
QED
Theorem self_apply:
 runD (residual self p) s (n+27) w = (OK (residual p s),w)
Proof
 ‘n+27 = SUC ^bodyFuel’ by decide_tac >>
 PURE_ASM_REWRITE_TAC [exact_dispatch,read_self,bind_all] >> REFL_TAC
QED
Theorem universal_generation:
 ∀p s x n m w.
 runD genD p (m+27) w = (OK (compilerD p),w) ∧
 runD (compilerD p) s (m+27) w = (OK (residual p s),w) ∧
 runD (residual p s) x (SUC (SUC (SUC (SUC n)))) w =
 goK (table p) 2 [s;x] (SUC (SUC (SUC n))) w
Proof simp [genD_def,compilerD_def,self_apply,exact_dispatch]
QED
Theorem universal_clients:
 entries p ⇒
 interact (FST(loadD (residual (rawCode p) s))) clients history
   (runD (residual (rawCode p) s) x (SUC (SUC (SUC (SUC n)))) w) =
 interact (labels 0 p) clients history
   (goK (labels 0 p) 2 [s;x] (SUC (SUC (SUC n))) w)
Proof simp [load_residual,exact_dispatch,raw_entry]
QED
val _=export_theory();
