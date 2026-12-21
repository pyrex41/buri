open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open SiteITheory GatherITheory LexicalTheory InvertTheory RawTheory ActiveKeysTheory AllocationKeysTheory
 ShapeWireTheory ContractDriverTheory OnlineContractTheory OriginDTheory;
val _=new_theory "ExampleI";
Theorem raw_legalI:
 ∀xs. legalI F (rawC xs)
Proof
 Induct >> simp [rawC_def,legalI_closure] >>
 simp [enc_def] >> irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty]
QED
Theorem raw_scopedI:
 ∀xs ds vs. MEM 57 vs ⇒ scopedI ds vs (rawC xs)
Proof
 Induct >> simp [rawC_def] >> rpt strip_tac
 >- (irule scopedI_unary >> simp [scopedI_variable])
 >> irule scopedI_closure >> simp []
QED
Theorem packet_wfI:
 specWF (programC (rawC xs))
Proof
simp [specWF_def] >> qexists_tac ‘[(2,enc [Sym 113;Sym 36],enc [Sym 5;Sym 186;enc [Sym 7;Sym 113;enc [Sym 43;Sym 36]]]);(186,enc [Sym 57],rawC xs)]’ >>
 simp [tableI_def,wfTableI_def,ALOOKUP_def,raw_legalI] >> rpt conj_tac
 >- simp [programC_def,enc_def,rowD_def]
 >- (simp [enc_def] >> irule legalI_call >> irule legalI_more >> simp [legalI_empty] >>
     irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty,SIMP_RULE (srw_ss()) [enc_def] legalI_effect])
 >> rpt strip_tac >> gvs []
 >> (TRY (qexists_tac ‘[113;36]’)) >> simp [raw_scopedI] >>
 PURE_REWRITE_TAC [prove(“enc [Sym 5;f;x] = Cell (Sym 5) (Cell f (enc [x]))”,simp [enc_def])] >>
 irule scopedI_call >> reverse conj_tac >- (qexistsl_tac [‘rawC xs’,‘[57]’] >> simp [ALOOKUP_def]) >> simp [] >>
 irule scopedI_binary >> simp [scopedI_variable] >> irule scopedI_unary >> simp [scopedI_variable]
QED
Theorem packet_onlineI:
 ¬MEM 57 xs ⇒ ∃r d. specOnline (programC (rawC xs)) s r d ∧
 specTotalOrigins (programC (rawC xs)) r d ∧ specInjectiveAcrossKeys (programC (rawC xs)) r d
Proof
 strip_tac >>
 ‘∃r d. specOnline (programC (rawC xs)) s r d’ by
 (simp [specOnline_def,onlineC,outputC_def,rootKey_def,keysS_def,quoteD_def,enc_def]) >>
 metis_tac [packet_wfI,site_mapping_complete]
QED
val _=export_theory();
