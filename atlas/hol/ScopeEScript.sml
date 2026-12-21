open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory ContractGraphTheory;
open GenerateTheory KeySoundTheory Dispatch5Theory AllocationKeysTheory Work5Theory
 InvertTheory OriginDTheory SourceDTheory LexicalTheory GatherITheory SiteITheory
 HelpersETheory RulesETheory TotalETheory;

val _=new_theory "ScopeE";
Definition signaturesE_def:
 signaturesE (ds:(num # datum # datum) list) =
 MAP (λ(i,ns,a). (Sym i,LENGTH (argsK ns))) ds
End
Theorem table_injE:
 ∀ds es. tableI ds = tableI es ⇔ ds = es
Proof
 Induct >> Cases_on ‘es’ >> simp [tableI_def] >>
 rpt gen_tac >> rpt (pairarg_tac >> fs []) >>
 TRY (PairCases_on ‘h’) >> TRY (PairCases_on ‘h'’) >> simp [tableI_def,rowD_def]
QED
Theorem signatureE:
 ALOOKUP ds i = SOME (enc (MAP Sym vs),a) ⇒ MEM (Sym i,LENGTH vs) (signaturesE ds)
Proof
 strip_tac >> simp [signaturesE_def,MEM_MAP] >>
 qexists_tac ‘(i,enc (MAP Sym vs),a)’ >> simp [unpack5] >> metis_tac [ALOOKUP_MEM]
QED
Theorem arityE:
 ∀ds. ALL_DISTINCT (MAP FST ds) ⇒ HelpersE$uniqueArity (signaturesE ds)
Proof
 simp [uniqueArity_def,signaturesE_def,MEM_MAP] >> rpt strip_tac >> PairCases_on ‘y’ >> PairCases_on ‘y'’ >> gvs [] >> imp_res_tac ALOOKUP_ALL_DISTINCT_MEM >> gvs []
QED
Theorem spine_syntaxE:
 ∀xs. (∀x. MEM x xs ⇒ syntaxE sigs vs F 0 x) ⇒ syntaxE sigs vs T (LENGTH xs) (enc xs)
Proof Induct >> simp [enc_def,syntaxE_nil] >> metis_tac [syntaxE_cons]
QED
Theorem scoped_syntaxE:
 ∀vs e. scopedI ds vs e ⇒ syntaxE (signaturesE ds) vs F 0 e
Proof
 ho_match_mp_tac (Q.SPEC ‘ds’ scopedI_ind) >> rpt conj_tac >> rpt strip_tac >>
 TRY (FIRST [irule syntaxE_var,irule syntaxE_quote,irule syntaxE_lam,irule syntaxE_branch] >> simp [] >> NO_TAC)
 >- (Cases_on ‘i=43’ >- simp [syntaxE_perform] >>
     PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule syntaxE_op >> qexists_tac ‘1’ >>
     conj_tac >- (fs [allowedE_def] >> metis_tac []) >> PURE_REWRITE_TAC [enc_def,ONE] >> metis_tac [syntaxE_cons,syntaxE_nil])
 >- (PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule syntaxE_op >> qexists_tac ‘2’ >>
     conj_tac >- simp [allowedE_def] >> PURE_REWRITE_TAC [enc_def,TWO,ONE] >> metis_tac [syntaxE_cons,syntaxE_nil])
 >> irule syntaxE_call >> qexists_tac ‘LENGTH xs’ >> metis_tac [spine_syntaxE,signatureE]
QED
val _=export_theory();




