open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;

open LocalETheory Dispatch5Theory;
val _=new_theory "CallE";
Definition formsE_def:
 (formsE (More a b) = a::formsE b) ∧ (formsE e = [])
End
Theorem forms_spineE:
 ∀es. formsE (spine5 es) = es
Proof Induct >> simp [formsE_def,spine5_def]
QED
Definition keepE_def:
 keepE k hist pat e ⇔
 if staticD pat then ∃v. pat = quoteD v ∧ probeE k.staticE e = SOME v
 else childOK k hist e
End
Definition packE_def:
 packE k ps es = spine5 (prune ps (MAP k.childE es))
End
Theorem packedE:
 ∀ps es. coversE k.staticE k.leftE ∧ LIST_REL (keepE k hist) ps es ⇒
 ∃obs. plan6 k.leftE ps (spine5 es) (packE k ps es) obs ∧
 (∀a b. MEM (a,b) obs ⇒ certE k hist k.leftE a k.rightE b)
Proof
 Induct >> Cases_on ‘es’ >> simp [packE_def,spine5_def,prune_def] >>
 TRY (strip_tac >> qexists_tac ‘[]’ >> simp [plan6_end6] >> NO_TAC) >>
 rpt strip_tac >> res_tac >> fs [keepE_def] >> IF_CASES_TAC >> gvs [childOK_def,spine5_def,packE_def]
 >- (qexists_tac ‘obs’ >> metis_tac [plan6_omit,probe_pureE])
 >> qexists_tac ‘(h,k.childE h)::obs’ >> simp [plan6_keep] >> metis_tac []
QED
Definition commonE_def:
 commonE k hist i es xs a ⇔ closedE k hist ∧ coversE k.staticE k.leftE ∧
 ALOOKUP k.srcE i = SOME (xs,a) ∧ LENGTH xs = LENGTH k.keyE ∧
 LIST_REL (keepE k hist) k.keyE es
End
Definition specLegalFold_def:
 specLegalFold e k hist ⇔ ∃i es xs a j b.
 e = Named i (spine5 es) ∧ commonE k hist i es xs a ∧
 ALOOKUP hist.targetsE (i,k.keyE) = SOME j ∧
 ALOOKUP k.dstE j = SOME (prune k.keyE xs,b) ∧
 (∀vs. LIST_REL fits6 k.keyE vs ⇒
 hist.obligationsE (ZIP (xs,vs)) a (ZIP (prune k.keyE xs,prune k.keyE vs)) b)
End
Definition specFold_def:
 specFold e k hist =
 let (i,args) = THE (case e of Named f x => SOME (f,x) | _ => NONE) in
 Named (THE (ALOOKUP hist.targetsE (i,k.keyE))) (packE k k.keyE (formsE args))
End
Theorem fold_certE:
 specLegalFold e k hist ⇒ certE k hist k.leftE e k.rightE (specFold e k hist)
Proof
 rw [specLegalFold_def,commonE_def,specFold_def,forms_spineE] >>
 drule_all packedE >> strip_tac >> fs [certE_def] >>
 irule certB_pruned >> qexistsl_tac [‘a’,‘b’,‘obs’,‘k.keyE’,‘xs’] >> simp [forms_spineE]
QED
Theorem fold_driving_sound:
 ∀call k hist. specLegalFold call k hist ⇒ specLocalSound k hist call (specFold call k hist)
Proof
 metis_tac [fold_certE,local_certE,specLegalFold_def,commonE_def]
QED
Theorem inline_stepE:
 ALOOKUP p i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ∧ plan6 l ps args rest obs ∧
 (∀x y m. MEM (x,y) obs ∧ m ≤ n ⇒ timed C p q m l x r y) ∧
 (∀vs. LIST_REL fits6 ps vs ⇒ timed C p q n (ZIP (xs,vs)) a
   ((tmp,enc (prune ps vs))::r) b) ⇒
 timed C p q (SUC n) l (Named i args) r (Local tmp rest b)
Proof
 rw [timed_def] >> irule tracks_step >> simp [evalK_def] >>
 PURE_ONCE_REWRITE_TAC [GSYM vec_eq] >>
 ho_match_mp_tac (GEN_ALL vec_bind) >> qexists_tac ‘values6 ps’ >> conj_tac
 >- (irule prune_run6 >> metis_tac [timed_def]) >>
 simp [values6_def,vec_eq] >> rpt strip_tac >> gvs [unpack5] >>
 ‘LENGTH xs = LENGTH vs’ by metis_tac [LIST_REL_LENGTH] >>
 simp [] >> metis_tac []
QED
Definition specLegalInline_def:
 specLegalInline e k hist ⇔ ∃i es xs a.
 e = Named i (spine5 es) ∧ commonE k hist i es xs a ∧
 (∀vs. LIST_REL fits6 k.keyE vs ⇒
 certE k hist (ZIP (xs,vs)) a ((k.tempE,enc (prune k.keyE vs))::k.rightE) (k.childE a))
End
Definition specInline_def:
 specInline e k (hist:historyE) =
 let (i,args) = THE (case e of Named f x => SOME (f,x) | _ => NONE);
     a = SND (THE (ALOOKUP k.srcE i))
 in Local k.tempE (packE k k.keyE (formsE args)) (k.childE a)
End
Theorem inline_driving_sound:
 ∀call k hist. specLegalInline call k hist ⇒ specLocalSound k hist call (specInline call k hist)
Proof
 rw [specLegalInline_def,commonE_def,specInline_def,forms_spineE] >>
 drule_all packedE >> strip_tac >> irule local_timeE >> simp [] >>
 Cases >- simp [idle] >>
 irule inline_stepE >> qexistsl_tac [‘a’,‘obs’,‘k.keyE’,‘xs’] >> simp [forms_spineE] >>
 fs [certE_def,closedE_def] >> metis_tac [guardedB]
QED
val _=export_theory();



