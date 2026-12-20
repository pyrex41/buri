fun vmRootFetch pc raw = prove(
 “!m ex regs st. vmRootFieldsCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = 4w”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [vmRootFieldsCode021_def,vmRootFieldsBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val vm_root_fields_step13 = prove(
 “!m ex regs st vm root13. vmRootFieldsCode021 m ex /\ regs 10 = vm /\
    vmRootFieldsLayout021 vm /\ readLE021 8 m (vm + 0x140w) = SOME root13 /\
    bareStateL3021 m regs 0x110ccw st ==>
    bareStateL3021 m ((13 =+ root13) regs) 0x110d0w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (vmRootFetch “0x110ccw:word64” “riscv$Word 0x14053683w”) >> strip_tac >>
 drule (prove(“!vm:word64. vmRootFieldsLayout021 vm ==> (vm + 0x140w) && 7w = 0w”, gen_tac >> strip_tac >> pop_assum (mp_tac o CONJUNCT1 o REWRITE_RULE [vmRootFieldsLayout021_def]) >> blastLib.BBLAST_TAC)) >> disch_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`10w`,`0x140w`,`13w`,`vm+0x140w`,`root13`] ld_frame) >>
 mp_tac (Q.SPECL [`m`,`vm+0x140w`,`root13`,`s`] alignedReadL3021) >>
 mp_tac (Q.SPEC `vm+0x140w` align_bits) >>
 simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x14053683w”,Run_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
val vm_root_fields_step14 = prove(
 “!m ex regs st vm root14. vmRootFieldsCode021 m ex /\ regs 10 = vm /\
    vmRootFieldsLayout021 vm /\ readLE021 8 m (vm + 0x148w) = SOME root14 /\
    bareStateL3021 m regs 0x110d0w st ==>
    bareStateL3021 m ((14 =+ root14) regs) 0x110d4w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (vmRootFetch “0x110d0w:word64” “riscv$Word 0x14853703w”) >> strip_tac >>
 drule (prove(“!vm:word64. vmRootFieldsLayout021 vm ==> (vm + 0x148w) && 7w = 0w”, gen_tac >> strip_tac >> pop_assum (mp_tac o CONJUNCT1 o REWRITE_RULE [vmRootFieldsLayout021_def]) >> blastLib.BBLAST_TAC)) >> disch_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`10w`,`0x148w`,`14w`,`vm+0x148w`,`root14`] ld_frame) >>
 mp_tac (Q.SPECL [`m`,`vm+0x148w`,`root14`,`s`] alignedReadL3021) >>
 mp_tac (Q.SPEC `vm+0x148w` align_bits) >>
 simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x14853703w”,Run_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
val vm_root_fields_step10 = prove(
 “!m ex regs st vm root10. vmRootFieldsCode021 m ex /\ regs 10 = vm /\
    vmRootFieldsLayout021 vm /\ readLE021 8 m (vm + 0x138w) = SOME root10 /\
    bareStateL3021 m regs 0x110d4w st ==>
    bareStateL3021 m ((10 =+ root10) regs) 0x110d8w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (vmRootFetch “0x110d4w:word64” “riscv$Word 0x13853503w”) >> strip_tac >>
 drule (prove(“!vm:word64. vmRootFieldsLayout021 vm ==> (vm + 0x138w) && 7w = 0w”, gen_tac >> strip_tac >> pop_assum (mp_tac o CONJUNCT1 o REWRITE_RULE [vmRootFieldsLayout021_def]) >> blastLib.BBLAST_TAC)) >> disch_tac >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`10w`,`0x138w`,`10w`,`vm+0x138w`,`root10`] ld_frame) >>
 mp_tac (Q.SPECL [`m`,`vm+0x138w`,`root10`,`s`] alignedReadL3021) >>
 mp_tac (Q.SPEC `vm+0x138w` align_bits) >>
 simp [] >> rpt disch_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x13853503w”,Run_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);
