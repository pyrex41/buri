open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory
 SpecializeTheory MachineTheory ClockTheory InlineTheory DepthTheory
 CoreReadTheory UniversalTheory HeapTheory SharingTheory OptimizeTheory
 DriveTheory FrontTheory PipelineTheory;
val _=new_theory "Publish";
Datatype:
 artifact = Specialized functions num num datum expr
          | Linked functions num
          | Invalid
End
Definition specialize_def:
 specialize p i s =
 case ALOOKUP p i of
   SOME ([u;v],b) => Specialized (optimize p) u v s (drive (SOME u) s b)
 | _ => Invalid
End
Definition execute_def:
 (execute (Specialized q u v s b) x n w = evalK q n [(u,s);(v,x)] b w) ∧
 (execute (Linked q j) x n w = goK q j [x] n w) ∧
 (execute Invalid x n w = bad w)
End
Theorem specialize_sound:
 ∀p i s x n w. execute (specialize p i s) x n w = goK p i [s;x] n w
Proof
 simp [specialize_def,goK_def] >> rpt gen_tac >>
 Cases_on ‘ALOOKUP p i’ >> simp [execute_def] >>
 rename1 ‘ALOOKUP p i = SOME pair’ >> PairCases_on ‘pair’ >>
 Cases_on ‘pair0’ >> simp [execute_def] >>
 Cases_on ‘t’ >> simp [execute_def] >>
 Cases_on ‘t'’ >> simp [execute_def,optimize_all,drive_sound,ALOOKUP_def]
QED
Theorem follow:
 ∀ks log r. interact (optimize p) ks log r = interact p ks log r
Proof Induct >> simp [interact_def,optimize_all]
QED
Theorem closure_clients:
 ∀p i s x n w ks log.
 interact (optimize p) ks log (execute (specialize p i s) x n w) =
 interact p ks log (goK p i [s;x] n w)
Proof simp [follow,specialize_sound]
QED
Definition install_def:
 install d = let (p,e) = loadD d in
 case e of
   Named i (More (Quoted s) (More (Var v) (Lit Nil))) =>
    if v = 36 then specialize p i s else Invalid
 | _ => Invalid
End
Theorem load_opt:
 install (residual p s) = specialize (table p) 2 s
Proof simp [install_def,load_residual,stub_def]
QED
Theorem binder_depth:
 goK binder 2 [p;s] (m+26) w = (OK (residual p s),w)
Proof
 ‘m+26 = ^(funpow 26 (fn t => mk_comb(“SUC”,t)) “m:num”)’ by decide_tac >>
 PURE_ASM_REWRITE_TAC [bind_all] >> REFL_TAC
QED
Theorem optimizing_projections:
 ∀p s x n m w.
 execute (install genD) p (m+26) w = (OK (compilerD p),w) ∧
 execute (install (compilerD p)) s (m+26) w = (OK (residual p s),w) ∧
 execute (install (residual p s)) x n w = goK (table p) 2 [s;x] n w
Proof
 simp [genD_def,compilerD_def,load_opt,specialize_sound,read_self,binder_depth]
QED
val _=export_theory();
