open HolKernel Parse boolLib bossLib listTheory pred_setTheory SpecializeTheory MachineTheory
 ClockTheory InlineTheory AtlasRowsTheory RawTheory KeysTheory SearchTheory KeySoundTheory;
val _=new_theory "AllKeys";
Definition agrees_def:
 agrees src dst k (f:oracle) (g:oracle) ⇔
 ∀name ps vs cb. k = enc [name;enc ps] ∧ LIST_REL holds ps vs ⇒
     g (dst k) (prune ps vs) cb = f (src name) vs cb
End
Inductive deriv:
[~same:] deriv src dst deps (λf:oracle. z:answer) (λg:oracle. z)
[~edge:] MEM (enc [name;enc ps]) deps ∧ LIST_REL holds ps vs ⇒
 deriv src dst deps (λf. f (src name) vs cb)
                    (λg. g (dst (enc [name;enc ps])) (prune ps vs) cb)
[~seq:] deriv src dst deps a b ∧
 (∀x. deriv src dst deps (λf. c f x) (λg. d g x)) ⇒
 deriv src dst deps (λf. bind (a f) (c f)) (λg. bind (b g) (d g))
End
Theorem deriv_sound:
 ∀src dst deps a b. deriv src dst deps a b ⇒
 ∀f g. (∀j. MEM j deps ⇒ agrees src dst j f g) ⇒ b g = a f
Proof
 ntac 3 gen_tac >> ho_match_mp_tac deriv_ind >> simp [agrees_def] >> rpt strip_tac
 >- metis_tac [] >>
 ‘d g = c f’ by (simp [FUN_EQ_THM] >> metis_tac []) >> metis_tac []
QED
Theorem selected_edge:
 eligible name ps xs h ∧ LIST_REL holds ps seed ⇒
 ∃rs why. calls [F;T;T;T;F] [name;enc xs;enc h] (edgeD name rs xs why) ∧
 ∀src dst deps vs cb. MEM (enc [name;enc rs]) deps ∧ LIST_REL holds ps vs ⇒
 deriv src dst deps (λf. f (src name) vs cb)
                    (λg. g (dst (enc [name;enc rs])) (prune rs vs) cb)
Proof
 strip_tac >> drule_all selected_key >> strip_tac >>
 qexistsl_tac [‘rs’,‘why’] >> simp [] >> metis_tac [deriv_edge]
QED
Definition rows_def:
 rows a b src dst next out ⇔
 ∀k h name ps vs cb. MEM (k,h) out ∧ k = enc [name;enc ps] ∧ LIST_REL holds ps vs ⇒
 deriv src dst (next k h) (λf. a f (src name) vs cb)
                          (λg. b g (dst k) (prune ps vs) cb)
End
Theorem all_keys:
 generated prog s next pars body out ∧ rows a b src dst next out ⇒
 ∀n k. MEM k (MAP FST out) ⇒ agrees src dst k (run a n) (run b n)
Proof
 simp [generated_def,rows_def,SUBSET_DEF] >> strip_tac >> Induct
 >- simp [agrees_def,run_def] >>
 simp [run_def] >> rpt strip_tac >>
 qpat_x_assum ‘MEM k _’ (strip_assume_tac o REWRITE_RULE [MEM_MAP,pairTheory.EXISTS_PROD]) >>
 gvs [] >> simp [agrees_def] >> rpt strip_tac >>
 Cases_on ‘y’ >> gvs [] >>
 qpat_x_assum ‘∀h name ps vs cb. _’ (qspecl_then [‘r’,‘name’,‘ps’,‘vs’,‘cb’] mp_tac) >> simp [] >>
 disch_then (mp_tac o MATCH_MP deriv_sound) >>
 disch_then (qspecl_then [‘run a n’,‘run b n’] mp_tac) >> simp [] >> metis_tac []
QED

Theorem every_key_heap:
 generated prog s next pars body out ∧ rows a b src dst next out ∧
 MEM (enc [name;enc ps]) (MAP FST out) ∧ LIST_REL holds ps vs ∧
 (∀n. normal n p i (LENGTH vs) (run a n (src name))) ∧
 (∀n. normal n q j (LENGTH (prune ps vs)) (run b n (dst (enc [name;enc ps])))) ⇒
 ∀w obs. completes p i vs w obs ⇔ completes q j (prune ps vs) w obs
Proof
 strip_tac >> drule_all all_keys >> simp [agrees_def] >> strip_tac >>
 irule row_sound >> qexistsl_tac [‘a’,‘LENGTH vs’,‘b’,‘LENGTH (prune ps vs)’,‘src name’,‘dst (enc [name;enc ps])’] >>
 simp [] >> metis_tac []
QED

Theorem root_agreement:
 generated prog s next pars body out ∧ rows a b src dst next out ⇒
 ∀n x cb. run b n (dst (rootKey s)) [x] cb = run a n (src (Sym 2)) [s;x] cb
Proof
 strip_tac >> rpt gen_tac >>
 ‘MEM (rootKey s) (MAP FST out)’ by fs [generated_def] >>
 drule_all all_keys >> disch_then (qspec_then ‘n’ mp_tac) >>
 simp [agrees_def] >>
 disch_then (qspecl_then [‘Sym 2’,‘[quoteD s;Sym 9]’,‘[s;x]’,‘cb’] mp_tac) >>
 simp [holds_literal,holds_any,prune_def,staticD_def] >>
 simp [rootKey_def,quoteD_def,enc_def]
QED
val _=export_theory();

