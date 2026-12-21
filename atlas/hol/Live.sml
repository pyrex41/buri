open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
 CoreReadTheory FrontTheory UniversalTheory SplitTheory;
val _=new_theory "Live";
fun term name =
 let val file=TextIO.openIn (name^".datum")
     val s=TextIO.inputAll file before TextIO.closeIn file
 in Parse.typedTerm [QUOTE s] “:datum” end;
val _=save_thm("live_artifacts",prove(
 “self = ^(term "binder") ∧ genD = ^(term "gen") ∧
  compilerD (rawCode original) = ^(term "comp") ∧
  residual (rawCode original) (Num 7) = ^(term "res")”,
 REWRITE_TAC [original_def] >> EVAL_TAC));
Definition probe_def:
 probe : functions = [(2,[113;36],
   Local 131 (Edge 1 (Var 36)) (Lam 0 (SOME 60)
    (View (More (Var 131) (More (Var 113) (More (Var 60) (Lit Nil)))))))]
End
val _=save_thm("live_capture",prove(“sourceD probe = SOME ^(term "capture")”,
 EVAL_TAC >> simp []));
val _=export_theory();
