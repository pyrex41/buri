open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;
open GenerateTheory KeySoundTheory Dispatch5Theory AllocationKeysTheory Work5Theory
 InvertTheory OriginDTheory SourceDTheory LexicalTheory GatherITheory SiteITheory
 HelpersETheory RulesETheory TotalETheory;

open ScopeETheory;
val _=new_theory "DriveE";
Definition defsE_def:
 defsE p = @ds. tableI ds = p
End
Theorem decodeE[simp]:
 defsE (tableI ds) = ds
Proof simp [defsE_def,table_injE]
QED
Definition specLegalRow_def:
 specLegalRow p (i,ps) hist e ⇔
 (∃vs seed. ALOOKUP (defsE p) i = SOME (formalsE vs,e) ∧ LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed) ∧
 EVERY (HelpersE$legal (signaturesE (defsE p))) hist
End
Definition paramsE_def:
 paramsE p i = FST (THE (ALOOKUP (defsE p) i))
End
(* Graph of the two actual executions, without a checker or syntax premise. *)
Definition runsE_def:
 runsE p (i,ps) hist e (r,d,edges) ⇔
 emitE e (paramsE p i) (enc ps) (enc hist) (enc [Sym i]) r d ∧
 acalls [F;F;T;F;F] [r;enc hist;Nil] (pushes (enc hist) edges Nil)
End
Definition specDrive_def:
 specDrive p k hist e =
 if ∃x. runsE p k hist e x then SOME (@x. runsE p k hist e x) else NONE
End
Definition specDerivation_def:
 specDerivation p (i,ps) e r d ⇔ checkedD (enc [Sym i]) e r ∧
 ∃hist. specLegalRow p (i,ps) hist e ∧
 deriveE F e (paramsE p i) (enc ps) (enc hist) (enc [Sym i]) r d
End
Definition specExactEdges_def:
 specExactEdges p (i:num,ps:datum list) r (d:datum) edges ⇔
 scan F r edges ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) edges ∧
 (∀h todo v. acalls [F;F;T;F;F] [r;h;todo] v ⇔ v = pushes h edges todo)
End
Theorem pushes_injE:
 ∀xs ys. pushes h xs Nil = pushes h ys Nil ⇔ xs = ys
Proof Induct >> Cases_on ‘ys’ >> simp [pushes_def]
QED
Theorem runs_uniqueE:
 ∀p k hist e x y. runsE p k hist e x ∧ runsE p k hist e y ⇒ x=y
Proof
 rpt gen_tac >> PairCases_on ‘k’ >> PairCases_on ‘x’ >> PairCases_on ‘y’ >>
 simp [runsE_def,emitE_def] >> rpt strip_tac >>
 ‘Cell x0 x1 = Cell y0 y1’ by metis_tac [w_unique_call] >>
 gvs [] >> metis_tac [w_unique_call,pushes_injE]
QED
Theorem drive_exactE:
 specDrive p k hist e = SOME x ⇔ runsE p k hist e x
Proof
 Cases_on ‘∃z. runsE p k hist e z’ >> simp [specDrive_def] >- (SELECT_ELIM_TAC >> metis_tac [runs_uniqueE]) >> metis_tac []
QED
Theorem collect_exactE:
 scan F r edges ⇒ ∀h todo v. acalls [F;F;T;F;F] [r;h;todo] v ⇔ v = pushes h edges todo
Proof strip_tac >> drule w_scan_run >> simp [] >> metis_tac [w_unique_call]
QED
Theorem legal_inputE:
 specWF p ∧ specLegalRow p (i,ps) hist e ⇒
 HelpersE$uniqueArity (signaturesE (defsE p)) ∧ EVERY (HelpersE$legal (signaturesE (defsE p))) hist ∧ legalI F e ∧
 ∃vs seed. paramsE p i = formalsE vs ∧ LENGTH vs = LENGTH ps ∧ LIST_REL holds ps seed ∧
 syntaxE (signaturesE (defsE p)) vs F 0 e
Proof
 rw [specWF_def,specLegalRow_def,paramsE_def] >> gvs [wfTableI_def,EVERY_MEM] >>
 TRY (metis_tac [arityE] >> NO_TAC) >>
 imp_res_tac ALOOKUP_MEM >> res_tac >> gvs [formalsE_def] >>
 TRY (qpat_x_assum ‘∀e. MEM e ds ⇒ _’ (qspec_then ‘(i,enc (MAP Sym vs''),e)’ mp_tac) >> simp [] >> NO_TAC) >>
 qexistsl_tac [‘vs''’,‘seed’] >> simp [scoped_syntaxE] >> metis_tac [LENGTH_MAP]
QED




Theorem derived_sourceE:
 legalI F e ∧ deriveE F e ns ps h z r d ⇒ checkedD z e r
Proof
 strip_tac >> drule replay_valid >> simp [emitE_def,acalls_def,yields_def] >>
 strip_tac >> first_x_assum (qspec_then ‘b’ mp_tac) >> simp [] >>
 strip_tac >> drule_all drive_sourceI >> simp [frontI_def]
QED
Theorem row_witnessE:
 specWF p ∧ specLegalRow p (i,ps) hist e ⇒
 ∃r d edges. deriveE F e (paramsE p i) (enc ps) (enc hist) (enc [Sym i]) r d ∧
 scan F r edges ∧ EVERY (HelpersE$bounded (signaturesE (defsE p)) hist) edges ∧
 checkedD (enc [Sym i]) e r
Proof
 strip_tac >> drule_all legal_inputE >> strip_tac >>
 drule_all syntax_totalE >> disch_then (qspec_then ‘enc [Sym i]’ mp_tac) >> simp [] >> strip_tac >> drule tidy_parts >> simp [scanned_def] >> metis_tac [derived_sourceE]
QED
Theorem generatedE:
 specWF p ∧ specLegalRow p (i,ps) hist e ⇒
 ∃r d edges. specDrive p (i,ps) hist e = SOME (r,d,edges) ∧
 deriveE F e (paramsE p i) (enc ps) (enc hist) (enc [Sym i]) r d ∧
 specDerivation p (i,ps) e r d ∧ specExactEdges p (i,ps) r d edges ∧
 EVERY (HelpersE$bounded (signaturesE (defsE p)) hist) edges
Proof
 strip_tac >> drule_all row_witnessE >> strip_tac >>
 qexistsl_tac [‘r’,‘d’,‘edges’] >>
 drule replay_valid >> drule collect_exactE >>
 simp [drive_exactE,runsE_def,specDerivation_def,specExactEdges_def] >>
 rpt strip_tac >> TRY (metis_tac [] >> NO_TAC) >>
 fs [EVERY_MEM,bounded_def] >> metis_tac []
QED
Theorem drive_produces_derivation:
 ∀p k hist e. specWF p ∧ specLegalRow p k hist e ⇒ ∃r d edges. specDrive p k hist e = SOME (r,d,edges) ∧ specDerivation p k e r d ∧ specExactEdges p k r d edges
Proof rpt gen_tac >> PairCases_on ‘k’ >> metis_tac [generatedE]
QED
val _=export_theory();




