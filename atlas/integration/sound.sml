(* Reconstruct coverage from checker obligations, without assuming that
   an online driver produced the rows. Adapted from RowsG and CoverageJ. *)
Theorem checked_rows:
 ∀p s r d. specWF p ∧ specCheck p s r d ⇒ ∃rs.
 r = bodiesI rs ∧ d = proofsI rs ∧ EVERY (signedG p) rs ∧
 ALL_DISTINCT (MAP FST rs) ∧ MEM (rootKey s) (MAP FST rs)
Proof
 simp [specCheck_def,specUniqueTargets_def,specEntry_def] >> rpt strip_tac >>
 ‘rs' = tuplesF p out’ by
 (mp_tac (Q.SPEC ‘tuplesF p out’ zip_exactG) >> simp [tuplesF] >>
  metis_tac [zip_exactG,optionTheory.SOME_11]) >>
 qexists_tac ‘rs'’ >> simp [] >> gvs [tuplesF] >>
 conj_tac
 >- (simp [tuplesF_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >> rpt gen_tac >>
     pairarg_tac >> simp [] >> metis_tac [signatureG])
 >> simp [MEM_MAP] >> metis_tac [pairTheory.FST]
QED

Theorem checked_root:
 ∀p s r d. specWF p ∧ specCheck p s r d ⇒ coveredJ (linkO p r d) (rootKey s)
Proof
 rpt strip_tac >> drule_all checked_rows >> strip_tac >>
 fs [MEM_MAP,EVERY_MEM] >> PairCases_on ‘y’ >> gvs [linkO_def] >>
 metis_tac [oneJ]
QED
val checked_execution=prove(
 “∀p s r d x. specWF p ∧ entry29 r=rootKey s ∧ specCheck p s r d ⇒
 let k=linkO p r d in
 ∃u v a b. netH k [(u,s);(v,x)] a [(v,x)] b ∧
 specRun p [s;x]=(k.srcH,λn. evalK k.srcH n [(u,s);(v,x)] a initial) ∧
 specRun r [x]=(k.dstH,λn. evalK k.dstH n [(v,x)] b initial)”,
 rpt gen_tac >> strip_tac >> drule_all checked_root >> strip_tac >>
 drule root_coverageJ >> strip_tac >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> qexistsl_tac [‘u’,‘v’,‘a’,‘b’] >>
 fs [specRun_def,ClockTheory.goK_def,linkO_def,linkJ_def,rootKey_def,enc_def,quoteD_def]);
val preservation=store_thm("entry_preservation",
 “∀p s r d. specWF p ∧ entry29 r=rootKey s ∧ specCheck p s r d ⇒
 ∀x. specObsEq (specRun p [s;x]) (specRun r [x])”,
 rpt strip_tac >> drule_all checked_execution >> disch_then (qspec_then ‘x’ mp_tac) >>
 drule check_implies_closedBound >> simp [] >> rpt strip_tac >> simp [specObsEq_def] >>
 conj_tac >- (irule clientsBound >> qexists_tac ‘netH (linkO p r d)’ >> metis_tac [closedBound_def,initial_related]) >>
 irule bounded_prefix_clients >> qexists_tac ‘netH (linkO p r d)’ >> metis_tac [closedBound_def,initial_related]);

(* The exact tape goes to the modeled source checker. No assumption about
   which generator, if any, supplied these bytes. *)
Definition checksW_def:
 checksW P p s r d w ⇔
   ∃m fuel. sourceStore shenFile = SOME m ∧
     runB P fuel <|ctl:=Eval (inputU p s r d w) invokeU;kont:=[];mem:=m|> =
       VDone [] (Normal (VBool T))
End

Theorem exact_check:
 ∀P p s r d w. P.stack_limit=NONE ∧ specWF p ⇒
   (checksW P p s r d w ⇔ sc_verify p s r d w)
Proof
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [‘P’,‘p’,‘s’,‘r’,‘d’,‘w’] source_execution) >>
 impl_tac >- simp [] >>
 disch_then (qx_choosel_then [‘m’,‘b’] strip_assume_tac) >>
 PURE_REWRITE_TAC [checksW_def] >> eq_tac
 >- (disch_then (qx_choosel_then [‘m2’,‘fuel’] strip_assume_tac) >>
     ‘m2=m’ by metis_tac [optionTheory.SOME_11] >> qpat_x_assum ‘m2=m’ SUBST_ALL_TAC >>
     first_x_assum (qspec_then ‘fuel’ mp_tac) >>
     Cases_on ‘fuel < b’ >> simp [])
 >> strip_tac >> qexistsl_tac [‘m’,‘b’] >> simp []
QED

Definition validatesW_def:
 validatesW P src core ir pr tape ⇔
   ∃p s r d w. parsedW src core ir pr p s r d ∧ readW tape=SOME w ∧
     allocationWF p ∧ entry29 r=rootKey s ∧ checksW P p s r d w
End

Theorem parsed_unique:
 ∀src core ir pr p s r d p' s' r' d'.
 parsedW src core ir pr p s r d ∧ parsedW src core ir pr p' s' r' d' ⇒
 p=p' ∧ s=s' ∧ r=r' ∧ d=d'
Proof
 simp [parsedW_def,enc_def] >> rpt strip_tac >> gvs []
QED

Theorem serialized_sound:
 ∀P src core ir pr tape p s r d x.
   P.stack_limit=NONE ∧ validatesW P src core ir pr tape ∧
   parsedW src core ir pr p s r d ⇒
   specObsEq (specRun p [s;x]) (specRun r [x])
Proof
 PURE_REWRITE_TAC [validatesW_def] >> rpt strip_tac >>
 ‘p=p' ∧ s=s' ∧ r=r' ∧ d=d'’ by metis_tac [parsed_unique] >> gvs [] >>
 ‘specWF p’ by metis_tac [allocationWF_def] >>
 ‘sc_verify p s r d w’ by metis_tac [exact_check] >>
 ‘specCheck p s r d’ by metis_tac [spec_equivalence] >> metis_tac [preservation]
QED

Theorem online_validates:
 ∀src core ir pr tape. acceptedW src core ir pr tape ⇒
 ∀P. P.stack_limit=NONE ⇒ validatesW P src core ir pr tape
Proof
 PURE_REWRITE_TAC [acceptedW_def,validatesW_def] >> rpt strip_tac >>
 qexistsl_tac [‘p’,‘s’,‘r’,‘d’,‘w’] >>
 ‘specWF p’ by metis_tac [allocationWF_def] >>
 simp [] >> metis_tac [residual_entry,exact_check]
QED

val _ = save_thm ("validates_affine",MATCH_MP online_validates accepted_affine);
val _ = save_thm ("validates_tree",MATCH_MP online_validates accepted_tree);

Theorem validated_observations:
 ∀P src core ir pr tape.
   P.stack_limit=NONE ∧ validatesW P src core ir pr tape ⇒
   ∃p s r d. parsedW src core ir pr p s r d ∧
     ∀x. specObsEq (specRun p [s;x]) (specRun r [x])
Proof
 rpt gen_tac >> strip_tac >>
 qpat_assum ‘validatesW _ _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE [validatesW_def]) >>
 qexistsl_tac [‘p’,‘s’,‘r’,‘d’] >> metis_tac [serialized_sound]
QED

Theorem wrong_entry_rejected:
 ∀src core ir pr p s r d.
  parsedW src core ir pr p s r d ∧ entry29 r ≠ rootKey s ⇒
  ∀P tape. ¬validatesW P src core ir pr tape
Proof
 PURE_REWRITE_TAC [validatesW_def] >> metis_tac [parsed_unique]
QED

(* Reversing the actual tree rows preserves key membership but changes
   the execution entry. No claim about acceptance by the bare checker. *)
val [_,_,_,_,_,staticArg,rows,_] = snd (strip_comb (concl tree_parse));
val _ = save_thm ("reversed_tree_entry",prove(
 “MEM (rootKey ^staticArg) (MAP (FST o splitJ) (REVERSE (argsK ^rows))) ∧
   entry29 (enc (REVERSE (argsK ^rows))) ≠ rootKey ^staticArg”, EVAL_TAC));
