open AllocationDataTheory;
open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open ColumnsETheory;
open VectorHTheory GatherITheory InvertTheory LexicalTheory ScopeETheory DriveETheory Work5Theory RulesETheory TotalETheory IssuedTheory;
open TreeHTheory;
open InductHTheory ForwardHTheory ScopeHTheory BlockHTheory;
open DriverJTheory ContextualJTheory;
open TablesJTheory;
open ContextHTheory ColumnsJTheory CoverageJTheory;
open LocalJTheory AutoEscapeTheory FreshJTheory;
open ProjectKTheory ScopeKTheory RejectKTheory RejectHTheory WitnessJTheory;
open BoundsKTheory ColumnsKTheory ContextualKTheory DriverKTheory CaptureJTheory LocalETheory;
open LowerKTheory SimultaneousKTheory RefuteKTheory RecoverKTheory; open PolicyLTheory LinksLTheory; open BoundaryLTheory AgendaTheory pred_setTheory NamesMTheory WalkMTheory ValidMTheory AccumMTheory SlotsMTheory; open InvariantNTheory ProvenanceNTheory; val _=new_theory "PublicO";
Definition typedO_def:
 typedO ds vs a ⇔ scopedI ds vs a ∧ legalI F a
End
Definition spineO_def:
 spineO ds vs n a ⇔ ∃xs. a=enc xs ∧ LENGTH xs=n ∧ EVERY (typedO ds vs) xs
End
Theorem nilO:
 spineO ds vs 0 Nil
Proof simp [spineO_def,enc_def]
QED
Theorem consO:
 typedO ds vs a ∧ spineO ds vs n b ⇒ spineO ds vs (SUC n) (Cell a b)
Proof rw [spineO_def] >> qexists_tac ‘a::xs’ >> simp [enc_def]
QED
Theorem legalArgsO:
 ∀xs. EVERY (typedO ds vs) xs ⇒ legalI T (enc xs)
Proof Induct >> simp [enc_def,typedO_def,legalI_empty,legalI_more]
QED
Theorem lenO:
 (LENGTH xs=1 ⇔ ∃a. xs=[a]) ∧
 (LENGTH xs=2 ⇔ ∃a b. xs=[a;b]) ∧
 (LENGTH xs=3 ⇔ ∃a b c. xs=[a;b;c])
Proof
 Cases_on ‘xs’ >> simp [] >> Cases_on ‘t’ >> simp [] >> Cases_on ‘t'’ >> simp [] >> Cases_on ‘t’ >> simp []
QED
Theorem opO:
 opArityM j n ∧ spineO ds vs n a ⇒ typedO ds vs (Cell (Sym j) a)
Proof
 simp [spineO_def] >> strip_tac >> gvs [] >> drule legalArgsO >> strip_tac >>
 fs [opArityM_def,lenO] >> gvs [typedO_def,enc_def] >>
 simp [REWRITE_RULE [enc_def] scopedI_branch,REWRITE_RULE [enc_def] legalI_test,REWRITE_RULE [enc_def] legalI_effect] >>
 rpt conj_tac >> FIRST [irule (REWRITE_RULE [enc_def] scopedI_unary),irule (REWRITE_RULE [enc_def] scopedI_binary),irule legalI_operator] >> simp []
QED
Definition signatureO_def:
 signatureO ds f xs ⇔ ∃a. ALOOKUP ds f=SOME (formalsE xs,a:datum)
End
Definition coversO_def:
 coversO (p:(num # num list # datum) list) ds ⇔ ∀f xs e. MEM (f,xs,e) p ⇒ signatureO ds f xs
End
Definition helperO_def:
 helperO ds (f:num,vs:datum,a) ⇔ vs=Nil ∧ typedO ds [] a
End
Definition okO_def:
 okO ds m e vs (a,k:num,hs) ⇔ EVERY (helperO ds) hs ∧
 (if m then spineO ds vs (LENGTH (argsK e)) a else typedO ds vs a)
End
Theorem callO:
 signatureO ds f xs ∧ spineO ds vs (LENGTH xs) ys ⇒
 typedO ds vs (Cell (Sym 5) (Cell (Sym f) ys))
Proof
 simp [signatureO_def,spineO_def,typedO_def,formalsE_def] >> strip_tac >> gvs [] >>
 conj_tac >- (irule scopedI_call >> fs [EVERY_MEM,typedO_def] >> metis_tac []) >>
 irule legalI_call >> metis_tac [legalArgsO]
QED
Theorem padO:
 ∀n. typedO ds vs a ⇒ typedO ds vs (padM n a)
Proof
 Induct >> simp [padM_def,typedO_def] >> rpt strip_tac >>
 simp [enc_def,quoteD_def] >>
 FIRST [irule (REWRITE_RULE [enc_def] scopedI_binary),irule legalI_operator] >>
 simp [REWRITE_RULE [enc_def] scopedI_literal,legalI_more,legalI_empty,REWRITE_RULE [enc_def] legalI_quote] >> fs [typedO_def] >> metis_tac [legalI_more,legalI_empty,REWRITE_RULE [enc_def] legalI_quote]
QED
Theorem lamO:
 typedO ds (i::vs) b ⇒ typedO ds vs (closureM pol i b)
Proof simp [typedO_def,closureM_def,scopedI_closure,legalI_closure]
QED
Theorem containsO:
 ALL_DISTINCT (MAP FST ds) ∧ MEM (f,formalsE vs,e) ds ⇒ signatureO ds f vs
Proof simp [signatureO_def] >> metis_tac [ALOOKUP_ALL_DISTINCT_MEM]
QED
Theorem lambdaWalkO:
 ALL_DISTINCT (MAP FST ds) ∧
 (∀vs n y k hs. (∀v. freeM v F b ⇒ MEM v vs) ∧
  walkM site names sh fr F b vs n=(y,k,hs) ∧ set hs ⊆ set ds ⇒ okO ds F b vs (y,k,hs)) ∧
 (∀v. freeM v F (enc [Sym 42;Sym i;b]) ⇒ MEM v vs) ∧
 walkM site names sh fr F (enc [Sym 42;Sym i;b]) vs n=(y,k,hs) ∧ set hs ⊆ set ds ⇒
 okO ds F (enc [Sym 42;Sym i;b]) vs (y,k,hs)
Proof
 strip_tac >> drule bodyM >> strip_tac >>
 qpat_x_assum ‘walkM _ _ _ _ _ _ _ _ = _’ (mp_tac o PURE_REWRITE_RULE [enc_def,List.nth(CONJUNCTS walkM_def,3)]) >>
 Cases_on ‘capturesM vs (enc [Sym 42;Sym i;b])’ >> fs [enc_def] >>
 pairarg_tac >> simp [] >> strip_tac >> gvs [INSERT_SUBSET]
 >- (res_tac >> fs [okO_def] >> metis_tac [lamO])
 >> ‘okO ds F b [i] (y',k,ds')’ by metis_tac [MEM] >>
 fs [okO_def,helperO_def] >> conj_tac >- metis_tac [padO,lamO] >>
 irule callO >> qexists_tac ‘[]’ >> simp [nilO] >> irule containsO >>
 simp [formalsE_def,enc_def] >> metis_tac []
QED
Theorem opSafeO:
 opArityM j n ⇒ j ≠ 8 ∧ j ≠ 5 ∧ j ≠ 42 ∧ j ≠ 167
Proof simp [opArityM_def] >> metis_tac []
QED
Theorem walkO:
 ALL_DISTINCT (MAP FST ds) ∧ coversO p ds ⇒
 ∀env m e. validM p env m e ⇒ ∀vs n y k hs. (∀v. freeM v m e ⇒ MEM v vs) ∧
 walkM site names sh fr m e vs n=(y,k,hs) ∧ set hs ⊆ set ds ⇒ okO ds m e vs (y,k,hs)
Proof
 strip_tac >> ho_match_mp_tac (Q.SPEC ‘p’ validM_ind) >> rpt conj_tac >> rpt gen_tac
 >- (simp [walkM_def,freeM_def,okO_def,typedO_def,legalI_lookup,scopedI_variable] >> metis_tac [])
 >- (simp [enc_def,walkM_def] >> rpt strip_tac >> gvs [okO_def,typedO_def,REWRITE_RULE [enc_def] legalI_quote,REWRITE_RULE [enc_def] scopedI_literal])
 >- metis_tac [lambdaWalkO]
 >- (simp [freeM_def,callWalkM] >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
     pairarg_tac >> strip_tac >> gvs [] >> res_tac >> fs [okO_def,arityM_def,coversO_def] >>
     metis_tac [callO,ALOOKUP_MEM])
 >- (strip_tac >> drule opSafeO >> strip_tac >> simp [operatorM] >> rpt gen_tac >>
     pairarg_tac >> strip_tac >> gvs [] >> res_tac >> fs [okO_def] >> metis_tac [opO])
 >- (simp [walkM_def] >> rpt strip_tac >> gvs [okO_def,argsK_def,nilO])
 >> simp [walkM_def,freeM_def] >> strip_tac >> rpt gen_tac >> pairarg_tac >> fs [] >> pairarg_tac >> fs [] >>
 strip_tac >> gvs [okO_def,argsK_def] >>
 ‘(∀v. freeM v F e ⇒ MEM v vs) ∧ (∀v. freeM v T e' ⇒ MEM v vs)’ by metis_tac [] >> res_tac >> metis_tac [consO]
QED
Definition wellO_def:
 wellO ds (f:num,ns,e) ⇔ ∃xs. ns=formalsE xs ∧ ALL_DISTINCT xs ∧ typedO ds xs e
End
Theorem defsSigO:
 ∀p n ys k hs. defsM site names sh fr p n=(ys,k,hs) ⇒
 ∀f xs e. MEM (f,xs,e) p ⇒ ∃y. MEM (f,formalsE xs,y) ys
Proof
 Induct >> simp [defsM_def] >> gen_tac >> PairCases_on ‘h’ >> simp [defsM_def] >>
 rpt gen_tac >> rpt (pairarg_tac >> fs []) >> strip_tac >> gvs [formalsE_def] >> metis_tac []
QED
Theorem programSigO:
 ALL_DISTINCT (MAP FST (programM site sh fr p)) ⇒ coversO p (programM site sh fr p)
Proof
 simp [coversO_def,programM_def] >> pairarg_tac >> fs [] >> rpt strip_tac >>
 drule_all defsSigO >> strip_tac >> irule containsO >> simp [] >> metis_tac []
QED
Theorem rowO:
 ALL_DISTINCT (MAP FST ds) ∧ coversO p ds ∧ ALL_DISTINCT xs ∧ validM p xs F e ∧
 walkM site names sh fr F e xs n=(a,k,hs) ∧ set hs ⊆ set ds ⇒
 wellO ds (f,formalsE xs,a) ∧ EVERY (wellO ds) hs
Proof
 strip_tac >> drule validScopeM >> strip_tac >>
 ‘okO ds F e xs (a,k,hs)’ by metis_tac [walkO] >>
 fs [okO_def,EVERY_MEM,wellO_def] >> conj_tac >- metis_tac [] >>
 rpt strip_tac >> PairCases_on ‘e'’ >> res_tac >> fs [helperO_def,wellO_def] >>
 qexists_tac ‘[]’ >> simp [formalsE_def,enc_def]
QED
Theorem defsO:
 ALL_DISTINCT (MAP FST ds) ∧ coversO p ds ⇒
 ∀ps n ys k hs. EVERY (λ(f,vs,e). ALL_DISTINCT vs ∧ validM p vs F e) ps ∧
 defsM site names sh fr ps n=(ys,k,hs) ∧ set hs ⊆ set ds ⇒ EVERY (wellO ds) (ys++hs)
Proof
 strip_tac >> Induct >> simp [defsM_def] >> gen_tac >> PairCases_on ‘h’ >> simp [defsM_def] >>
 rpt gen_tac >> rpt (pairarg_tac >> fs []) >> strip_tac >> gvs [] >>
 drule_all rowO >> simp [formalsE_def] >> metis_tac []
QED
Theorem wfO:
 acceptedM p ∧ ALL_DISTINCT (MAP FST ds) ∧ coversO p ds ∧ EVERY (wellO ds) ds ⇒ specWF (tableI ds)
Proof
 strip_tac >> simp [specWF_def] >> qexists_tac ‘ds’ >> simp [] >>
 fs [wfTableI_def,EVERY_MEM,acceptedM_def,arityM_def,lenO,coversO_def] >> rpt conj_tac
 >- (rpt strip_tac >> PairCases_on ‘e’ >> res_tac >> fs [wellO_def,typedO_def])
 >- (gvs [] >> ‘signatureO ds 2 [a;b']’ by metis_tac [ALOOKUP_MEM] >>
     fs [signatureO_def,formalsE_def] >> metis_tac [])
 >> rpt strip_tac >> res_tac >> fs [wellO_def,typedO_def,formalsE_def] >> metis_tac []
QED
Theorem classifiedO:
 acceptedM p ∧ distinctM site ⇒ specWF (tableI (programM site sh fr p))
Proof
 strip_tac >>
 ‘ALL_DISTINCT (MAP FST (programM site sh fr p))’ by metis_tac [acceptedAllocationM] >>
 drule programSigO >> strip_tac >>
 irule wfO >> simp [] >> reverse conj_tac >- metis_tac [] >>
 fs [programM_def,acceptedM_def] >> pairarg_tac >> fs [] >>
 mp_tac (Q.INST [‘p’|->‘p’,‘ds’|->‘ys++lifts’,‘site’|->‘site’,‘names’|->‘MAP FST p’,‘sh’|->‘sh’,‘fr’|->‘fr’] defsO) >> simp [] >> disch_then (qspecl_then [‘p’,‘0’,‘ys’,‘k’,‘lifts’] mp_tac) >> simp [SUBSET_UNION]
QED
val _=export_theory();
