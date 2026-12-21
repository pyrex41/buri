open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RawTheory SiteITheory LexicalTheory GatherITheory ProjectKTheory;
val _=new_theory "ScopeK";
Theorem wfK:
 specWF (inputK s)
Proof
 simp [specWF_def] >>
 qexists_tac ‘[(2,enc [Sym 113;Sym 36],enc [Sym 5;Sym 190;enc [Sym 7;enc [Sym 7;Sym 113;Sym 36];Sym 36];Sym 36]);
 (190,enc [Sym 113;Sym 36],relayK s);(186,enc [Sym 57;Sym 58],enc [Sym 19;enc [Sym 19;Sym 57]])]’ >>
 simp [tableI_def,wfTableI_def,ALOOKUP_def] >> rpt conj_tac
 >- simp [inputK_def,enc_def,rowD_def]
 >- (simp [enc_def] >> irule legalI_call >> irule legalI_more >> simp [legalI_more,legalI_lookup,legalI_empty] >>
     irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty] >> irule legalI_more >> simp [legalI_more,legalI_lookup,legalI_empty] >> irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty])
 >- (simp [relayK_def,enc_def] >> irule legalI_call >> irule legalI_more >> reverse conj_tac
     >- (irule legalI_more >> simp [legalI_empty] >> irule legalI_operator >>
         simp [legalI_more,legalI_empty,SIMP_RULE (srw_ss()) [enc_def] legalI_quote]) >>
     irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty,SIMP_RULE (srw_ss()) [enc_def] legalI_effect] >> irule legalI_more >> simp [legalI_more,legalI_lookup,legalI_empty,SIMP_RULE (srw_ss()) [enc_def] legalI_effect] >> irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty])
 >- (simp [enc_def] >> irule legalI_operator >> simp [] >> irule legalI_more >> simp [legalI_empty] >>
     irule legalI_operator >> simp [legalI_more,legalI_lookup,legalI_empty])
 >> rpt strip_tac >> gvs []
 >- (qexists_tac ‘[113;36]’ >> simp [] >>
     PURE_REWRITE_TAC [prove(“enc [Sym 5;f;x;y] = Cell (Sym 5) (Cell f (enc [x;y]))”,simp [enc_def])] >>
     irule scopedI_call >> reverse conj_tac >- (qexistsl_tac [‘relayK s’,‘[113;36]’] >> simp [ALOOKUP_def]) >>
     simp [scopedI_variable] >> rpt strip_tac >> gvs [scopedI_variable] >> irule scopedI_binary >> simp [scopedI_variable] >> irule scopedI_binary >> simp [scopedI_variable])
 >- (qexists_tac ‘[113;36]’ >> simp [relayK_def] >>
     PURE_REWRITE_TAC [prove(“enc [Sym 5;f;x;y] = Cell (Sym 5) (Cell f (enc [x;y]))”,simp [enc_def])] >>
     irule scopedI_call >> reverse conj_tac >- (qexistsl_tac [‘enc [Sym 19;enc [Sym 19;Sym 57]]’,‘[57;58]’] >> simp [ALOOKUP_def]) >>
     simp [scopedI_variable] >> rpt strip_tac >> gvs [scopedI_variable] >> TRY (irule scopedI_unary >> simp [scopedI_literal] >> NO_TAC) >> irule scopedI_binary >> simp [scopedI_variable] >> conj_tac >> irule scopedI_unary >> simp [scopedI_variable])
 >> qexists_tac ‘[57;58]’ >> simp [] >> irule scopedI_unary >> simp [] >> irule scopedI_unary >> simp [scopedI_variable]
QED
val _=export_theory();
