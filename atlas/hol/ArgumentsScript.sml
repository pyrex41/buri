open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open ContractGraphTheory IssuedContractTheory;

open GenerateContractTheory;

open KeySoundTheory;
val _=new_theory "Arguments";
Definition specFits_def: specFits key vs ⇔ LIST_REL holds key vs
End
Definition specRetain_def: specRetain key vs = prune key (vs:datum list)
End
Definition specRestore_def: specRestore key ds = restore key ds
End
Definition specRelatedEnv_def:
 specRelatedEnv key vs restored ⇔ restored = SOME vs ∧
 ∀xs:num list. LENGTH xs = LENGTH key ⇒
 OPTION_MAP (λws. ZIP (xs,ws)) restored = SOME (ZIP (xs,vs))
End
Theorem argument_reconstruction:
 ∀key vs. specFits key vs ⇒ specRelatedEnv key vs (specRestore key (specRetain key vs))
Proof simp [specFits_def,specRelatedEnv_def,specRestore_def,specRetain_def,restore_exact] >>
 rpt strip_tac >> simp [REWRITE_RULE [GSYM specFits_def] restore_exact] >>
 metis_tac [restore_exact,optionTheory.OPTION_MAP_DEF]
QED
Definition specLegalHistory_def:
 specLegalHistory hist key ⇔ LENGTH key = LENGTH hist ∧ ∃us. specFits hist us
End
Definition specWeakens_def:
 specWeakens key wide ⇔ LIST_REL retains key wide ∧
 (∀vs. specFits key vs ⇒ specFits wide vs)
End
Definition mergesA_def:
 mergesA key hist rs ⇔ acalls [T;T;F;F;T;F] [enc hist;enc key] (enc rs)
End
Definition specWiden_def:
 specWiden hist key = @rs. mergesA key hist rs
End
Theorem merge_unique:
 mergesA key hist a ∧ mergesA key hist b ⇒ a=b
Proof simp [mergesA_def] >> metis_tac [Work5Theory.w_unique_call,enc_inj]
QED
Theorem merge_exists:
 specLegalHistory hist key ∧ specFits key vs ⇒
 ∃rs. mergesA key hist rs ∧ specFits rs vs ∧ LIST_REL retains key rs
Proof rw [specLegalHistory_def,specFits_def,mergesA_def] >> mp_tac (Q.SPECL [‘hist’,‘key’,‘us’,‘vs’] AllocationKeysTheory.generalization) >> simp [] >> metis_tac []
QED
Theorem merge_selected:
 specLegalHistory hist key ∧ specFits key vs ⇒
 mergesA key hist (specWiden hist key) ∧ specFits (specWiden hist key) vs ∧
 LIST_REL retains key (specWiden hist key)
Proof
 strip_tac >> drule_all merge_exists >> strip_tac >>
 ‘mergesA key hist (specWiden hist key)’ by
 (simp [specWiden_def] >> SELECT_ELIM_TAC >> metis_tac []) >>
 metis_tac [merge_unique]
QED
Theorem generalization_preserves_contract:
 ∀key hist vs. specLegalHistory hist key ∧ specFits key vs ⇒ specFits (specWiden hist key) vs ∧ specWeakens key (specWiden hist key)
Proof metis_tac [merge_selected,specWeakens_def]
QED


Theorem selected_arguments:
 EVERY (ancestor f ps) (k::h) ∧ specFits ps vs ∧
 LIST_REL (λx p. acalls [T;T;F;T;F;T] [x] p) xs ps ⇒
 ∃rs why. acalls [T;F;F;F;T;T] [f;enc xs;enc (k::h)] (edgeD f rs xs why) ∧
 MEM why [Sym 32;Sym 72;Sym 82] ∧ specWeakens ps rs ∧
 specRelatedEnv rs vs (specRestore rs (specRetain rs vs))
Proof
 PURE_REWRITE_TAC [specFits_def] >> strip_tac >>
 drule_all AllocationKeysTheory.enter_ok >> strip_tac >>
 qexistsl_tac [‘rs'’,‘why’] >> asm_simp_tac std_ss [specWeakens_def] >>
 reverse conj_tac >- metis_tac [argument_reconstruction,specFits_def] >>
 rw [specFits_def] >>
 mp_tac (Q.SPECL [‘vs'’,‘xs’,‘ps’,‘k’,‘h’,‘f’] (GEN_ALL AllocationKeysTheory.enter_ok)) >>
 asm_simp_tac std_ss [] >> strip_tac >>
 ‘edgeD f rs' xs why = edgeD f rs'' xs why'’ by metis_tac [Work5Theory.w_unique_call] >>
 gvs [edgeD_def,enc_def,enc_inj]
QED
val _=export_theory();
