open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory ClockTheory InlineTheory AtlasRowsTheory;
val _ = new_theory "InlineTest";

Definition helper_def:
 helper : functions = [(0,[1],Var 1)]
End
Definition emit_def:
 emit x = Prim PerformK (More (Lit x) (Lit Nil))
End
Theorem emit_bound:
 models F (SUC n) helper [] (emit x) (effect x)
Proof
 ‘models F (SUC n) helper [] (More (Lit x) (Lit Nil))
   (bind (ret x) (λa. bind (ret Nil) (λb. ret (Cell a b))))’ by
     (irule more >> simp [leaf]) >>
 drule (Q.INST [‘op’ |-> ‘PerformK’] primitive) >>
 simp [bind_ret,argsK_def,primA_def,emit_def]
QED

Theorem effectful_inline:
 ∀x w obs. finishes helper [] (Named 0 (More (emit x) (Lit Nil))) w obs ⇔
            finishes helper [] (Local 1 (emit x) (Var 1)) w obs
Proof
 gen_tac >> irule inline_sound >>
 conj_tac >- (qexists_tac ‘λn. ret’ >> rw [] >> irule variable >> simp [ALOOKUP_def]) >>
 conj_tac >- (qexists_tac ‘λn. effect x’ >> simp [emit_bound]) >> simp [helper_def,ALOOKUP_def]
QED

Theorem unequal_fuel:
 FST (evalK helper 4 [] (Named 0 (More (emit Nil) (Lit Nil))) initial) = Timeout ∧
 observeK (evalK helper 4 [] (Local 1 (emit Nil) (Var 1)) initial) = ([Nil],OK (Num 0)) ∧
 observeK (evalK helper 5 [] (Named 0 (More (emit Nil) (Lit Nil))) initial) = ([Nil],OK (Num 0))
Proof EVAL_TAC
QED

(* A naive inliner can duplicate the argument. Refute the same observation
   at every possible fuel, rather than checking a single timeout. *)
Theorem duplicated_argument_refuted:
 finishes helper [] (Named 0 (More (emit Nil) (Lit Nil))) initial ([Nil],OK (Num 0)) ∧
 ¬finishes helper [] (SeqK (emit Nil) (emit Nil)) initial ([Nil],OK (Num 0))
Proof
 conj_tac >- (rw [finishes_def] >> qexists_tac ‘5’ >> EVAL_TAC) >>
 ‘∀n. models F (SUC n) helper [] (SeqK (emit Nil) (emit Nil))
    (bind (effect Nil) (λ_. effect Nil))’ by (gen_tac >> irule sequence >> simp [emit_bound]) >>
 pop_assum (mp_tac o HO_MATCH_MP (GEN_ALL finished_bounds)) >>
 simp [effect_def,bind_def,initial_def]
QED
val _=export_theory();
