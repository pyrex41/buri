open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
 CoreReadTheory UniversalTheory ClockTheory InlineTheory DepthTheory FrontTheory
 PipelineTheory BridgeTheory SplitTheory WitnessTheory OrderTheory;
val _=new_theory "Boundary";
fun stage result linked decoded =
 let fun args th = snd(strip_comb(concl th))
     val [p,i,x,v]=args result
     val [_,j,ir]=args linked
     val q=rhs(concl decoded)
     val intro=INST [“p:functions”|->p,“i:num”|->i,“x:datum”|->x,“v:datum”|->v,
                     “j:num”|->j,“ir:functions”|->ir,“q:functions”|->q] stage_intro
 in MP (MP (MP intro result) linked) decoded end;
val a=stage splitCompiler_emitted splitCompiler_linked splitCompiler_decoded;
val b=stage split_emitted split_linked split_decoded;
val encoded=CONJUNCT1 original_encoding;
val a'=CONV_RULE (RAND_CONV ALL_CONV) (PURE_REWRITE_RULE [SYM encoded] a);
Theorem split_input:
 sourceD original = SOME (rawCode original) ∧ table (rawCode original) = original ∧
 ordered split_KL
Proof REWRITE_TAC [original_def,split_KL_def] >> EVAL_TAC >> simp []
QED
Theorem split_difference:
 completes original 2 [Num 7;Num 0] initial ([],OK (Sym 1)) ∧
 ¬completes split_KL 2 [Num 0] initial ([],OK (Sym 1))
Proof
 ‘FST (goK original 2 [Num 7;Num 0] 12 initial) ≠ Timeout ∧
  FST (goK split_KL 2 [Num 0] 12 initial) ≠ Timeout’ by simp [split_observations] >>
 imp_res_tac deterministic >> simp [] >> REWRITE_TAC [original_def,split_KL_def] >> EVAL_TAC
QED
Theorem online_counterexample:
 sourceD original = SOME (rawCode original) ∧
 table (rawCode original) = original ∧
 builds generator_KL 1688 (rawCode original) splitCompiler_KL 92 ∧
 builds splitCompiler_KL 92 (Num 7) split_KL 2 ∧ ordered split_KL ∧
 ¬pipeline generator_KL 1688 (rawCode original) splitCompiler_KL 92
           (Num 7) split_KL 2 original 2
Proof
 simp [pipeline_def,split_input,a',b] >> metis_tac [split_difference]
QED
open SharingTheory;
val c=stage sharedCompiler_emitted sharedCompiler_linked sharedCompiler_decoded;
val d=stage shared_emitted shared_linked shared_decoded;
Definition repaired_def:
 repaired : functions =
  [HD original;(119,[131],Named 156 (Lit Nil));
   (156,[],fence 16 (Lam 0 (SOME 60) (Var 60)))]
End
val indata=List.nth(snd(strip_comb(concl c)),2);
val repair=save_thm("repaired_encoding",prove(
 “rawCode repaired = ^indata ∧ table ^indata = repaired ∧ ordered shared_KL”,
 REWRITE_TAC [repaired_def,original_def,shared_KL_def] >> EVAL_TAC));
val c'=PURE_REWRITE_RULE [SYM (CONJUNCT1 repair)] c;
Theorem repair_worlds:
 ∀s x w.
 FST (goK original 2 [s;x] 32 w) = OK (Sym 1) ∧
 goK repaired 2 [s;x] 32 w = goK original 2 [s;x] 32 w ∧
 goK shared_KL 3 [x] 32 w = goK original 2 [s;x] 32 w
Proof
 rpt gen_tac >> REWRITE_TAC [repaired_def,original_def,shared_KL_def] >> EVAL_TAC
QED
Theorem repaired_pipeline:
 pipeline generator_KL 1688 (rawCode repaired) sharedCompiler_KL 159
          (Num 7) shared_KL 3 original 2
Proof
 simp [pipeline_def,c',d] >> rpt gen_tac >>
 ‘FST (goK original 2 [Num 7;d] 32 w) ≠ Timeout ∧
  FST (goK shared_KL 3 [d] 32 w) ≠ Timeout’
 by metis_tac [repair_worlds,status_distinct] >>
 imp_res_tac deterministic >> metis_tac [repair_worlds]
QED
open GateTheory PublishTheory;
Theorem certified_repair:
 ∀s. publish original 2 s (Linked shared_KL 3)
Proof
 gen_tac >>
 match_mp_tac (Q.INST [‘k’ |-> ‘32’,‘m’ |-> ‘32’] (SPEC_ALL publish_finite)) >>
 metis_tac [repair_worlds,status_distinct]
QED
Theorem reject_split:
 ¬publish original 2 (Num 7) (Linked split_KL 2)
Proof metis_tac [split_difference,finish_link,publish_sound]
QED
val _=export_theory();
