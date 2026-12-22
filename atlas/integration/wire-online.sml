Definition affineCoreW_def:
 affineCoreW = tableI [(2,enc [Sym 1001;Sym 36],
   enc [Sym 29;enc [Sym 63;enc [Sym 19;Sym 1001];Sym 36];
        enc [Sym 19;enc [Sym 20;Sym 1001]]])]
End
Definition affineStaticW_def:
 affineStaticW = enc [Num 3;Num 2]
End
Definition affineRowsW_def:
 affineRowsW = enc [enc [rootKey affineStaticW;enc [Sym 36];
   enc [Sym 29;enc [Sym 63;enc [Sym 8;Num 3];Sym 36];enc [Sym 8;Num 2]]]]
End
Definition affineProofW_def:
 affineProofW = enc [enc [Sym 29;enc [Sym 63;enc [Sym 19;Sym 116];Sym 116];
                              enc [Sym 19;enc [Sym 20;Sym 116]]]]
End
Theorem affine_online:
 specOnline affineCoreW affineStaticW affineRowsW affineProofW
Proof
 simp [specOnline_def,acalls_def,affineCoreW_def,affineStaticW_def,affineRowsW_def,
       affineProofW_def,tableI_def,rowD_def,rootKey_def,quoteD_def,enc_def] >>
 MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >>
 CONV_TAC (LAND_CONV (driveconv NO_CONV)) >> REFL_TAC
QED

Theorem affine_wf:
 allocationWF affineCoreW
Proof
 simp [allocationWF_def,affineCoreW_def,decodeE,rowM_def,specWF_def,
       table_injE,wfTableI_def,ALOOKUP_def] >>
 rpt conj_tac
 >- (simp [enc_def] >> rpt (FIRST [irule legalI_operator,irule legalI_more,
             irule legalI_lookup,irule legalI_empty,conj_tac,CHANGED_TAC (simp [])]))
 >- (qexists_tac ‘[1001;36]’ >> simp [] >>
     rpt (FIRST [irule scopedI_unary,irule scopedI_binary,irule scopedI_variable,
                 conj_tac,CHANGED_TAC (simp [])]))
 >- (simp [enc_def] >> rpt (FIRST [irule checkedM_op,irule checkedM_more,
             irule checkedM_var,irule checkedM_nil,conj_tac,CHANGED_TAC (simp [])]))
QED
