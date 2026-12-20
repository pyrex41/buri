open buriL3VMRootFrame021Theory buriL3VMRootFields021Theory;

val vmRootFastState = prove(
 “!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
 rpt gen_tac >> qexists_tac
  `(ARB:riscv_state) with
     <| done := F; c_PC := K pc; c_NextFetch := K NONE;
        c_gpr := K (λr. regs (w2n r));
        c_MCSR := K ((MCSR ARB) with
          <| mtohost := 0w;
             mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
             mstatus := (MCSR ARB).mstatus with VM := 0w;
             mie := (MCSR ARB).mie with
               <| STIE := F; SSIE := F; HTIE := F;
                  HSIE := F; MTIE := F; MSIE := F |> |>);
        MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
 simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
       NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);

val image_addr_bound = prove(
 “!p:word64. p <+ (148w:word64) ==>
    (0x110c0w:word64) <=+ 0x110c0w + p /\
    0x110c0w + p <+ (0x11154w:word64)”, blastLib.BBLAST_TAC);
val fast_live_add = prove(
 “!a:word64. !i:num. w2n a + i < 2 ** 64 ==>
     w2n (a + n2w i) = w2n a + i”,
 rpt strip_tac >> `i < 2 ** 64` by decide_tac >>
 ASM_SIMP_TAC bool_ss [word_add_def,w2n_n2w,EVAL “dimword (:64)”,EVAL “2 ** 64”,LESS_MOD] >> fs [LESS_MOD]);
val fast_live_byte = prove(
 “!p a:word64. !put m x.
    w2n a + 8 < 2 ** 64 /\ (w2n p < w2n a \/ w2n a + 8 <= w2n p) ==>
    storeLE021 put m a x p = m p”,
 rpt gen_tac >> strip_tac >>
 `!i. i < 8 ==> p <> a + n2w i` by
   (rpt strip_tac >> `w2n (a + n2w i) = w2n a + i` by (irule fast_live_add >> decide_tac) >>
    gvs [] >> decide_tac) >>
 qpat_x_assum `!i. i < 8 ==> _` (fn th =>
    simp ([storeLE021_def,combinTheory.UPDATE_def] @
      map (fn i => SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) th)) [0,1,2,3,4,5,6,7])));
val fast_store_skip = prove(
 “!m a:word64 x i:num. i < 148 /\ w2n a + 8 < 2 ** 64 /\ 0x11154 <= w2n a ==>
    storeLE021 SOME m a x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_live_byte >>
 conj_tac >- first_assum ACCEPT_TAC >>
 `w2n ((0x110c0w:word64) + n2w i) = 69824 + i` by
    (mp_tac (ISPECL [“0x110c0w:word64”,“i:num”] fast_live_add) >> simp [] >> decide_tac) >>
 decide_tac);

val skip_20138 = prove(
 “!m x i. i < 148 ==> storeLE021 SOME m (0x20138w:word64) x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_store_skip >>
 conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- EVAL_TAC >> simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);
val skip_20140 = prove(
 “!m x i. i < 148 ==> storeLE021 SOME m (0x20140w:word64) x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_store_skip >>
 conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- EVAL_TAC >> simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);
val skip_20148 = prove(
 “!m x i. i < 148 ==> storeLE021 SOME m (0x20148w:word64) x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_store_skip >>
 conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- EVAL_TAC >> simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);
val skip_30000 = prove(
 “!m x i. i < 148 ==> storeLE021 SOME m (0x30000w:word64) x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_store_skip >>
 conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- EVAL_TAC >> simp [EVAL “readLE021 8 m a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);
val skip_30008 = prove(
 “!m x i. i < 148 ==> storeLE021 SOME m (0x30008w:word64) x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_store_skip >>
 conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- EVAL_TAC >> EVAL_TAC);
val skip_30010 = prove(
 “!m x i. i < 148 ==> storeLE021 SOME m (0x30010w:word64) x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_store_skip >>
 conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- EVAL_TAC >> EVAL_TAC);
val skip_30018 = prove(
 “!m x i. i < 148 ==> storeLE021 SOME m (0x30018w:word64) x (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> irule fast_store_skip >>
 conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- EVAL_TAC >> EVAL_TAC);

val fast_all_stores_preserve = prove(
 “!m i. i < 148 ==>
   (storeLE021 SOME
    (storeLE021 SOME
     (storeLE021 SOME
      (storeLE021 SOME
       (storeLE021 SOME
        (storeLE021 SOME
         (storeLE021 SOME m 0x20140w 4w) 0x20148w 8w)
         0x20138w 0x30000w)
        0x30000w 0x100w)
       0x30008w 0x101w)
      0x30010w 0x102w)
     0x30018w 0x103w) (0x110c0w + n2w i) = m (0x110c0w + n2w i)”,
 rpt strip_tac >> simp [skip_20138,skip_20140,skip_20148,
   skip_30000,skip_30008,skip_30010,skip_30018]);

val index8 = prove(
 “!i:num. i < 8 ==> i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7”,
 rpt strip_tac >> decide_tac);
val index4 = prove(
 “!i:num. i < 4 ==> i=0 \/ i=1 \/ i=2 \/ i=3”,
 rpt strip_tac >> decide_tac);

val image_preserved = prove(
 “!i:num. i < 148 ==>
   (let mem0 = vmRootImageMem021 in
    let mem1 = storeLE021 SOME mem0 0x20140w 4w in
    let mem2 = storeLE021 SOME mem1 0x20148w 8w in
    let mem3 = storeLE021 SOME mem2 0x20138w 0x30000w in
    let mem4 = storeLE021 SOME mem3 0x30000w 0x100w in
    let mem5 = storeLE021 SOME mem4 0x30008w 0x101w in
    let mem6 = storeLE021 SOME mem5 0x30010w 0x102w in
    storeLE021 SOME mem6 0x30018w 0x103w) (0x110c0w + n2w i) =
    vmRootImageMem021 (0x110c0w + n2w i)”,
 rpt strip_tac >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
 ASM_SIMP_TAC (srw_ss()) [skip_20140,skip_20148,skip_20138,
   skip_30000,skip_30008,skip_30010,skip_30018]);

val base_install = CONJUNCT1 checked_vm_root_image_witness;
val base_install_bytes = prove(
 “!i:num. i < 148 ==>
    vmRootImageMem021 (0x110c0w + n2w i) = SOME (EL i vmRootImageBytes021) /\
    vmRootImageExec021 (0x110c0w + n2w i)”,
 rpt gen_tac >> strip_tac >>
 mp_tac base_install >> simp [vmRootInstall021_def,vmRootImageBase021_def] >>
 strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp []);
val fast_install = prove(
 “vmRootInstall021 (let mem0 = vmRootImageMem021 in
    let mem1 = storeLE021 SOME mem0 0x20140w 4w in
    let mem2 = storeLE021 SOME mem1 0x20148w 8w in
    let mem3 = storeLE021 SOME mem2 0x20138w 0x30000w in
    let mem4 = storeLE021 SOME mem3 0x30000w 0x100w in
    let mem5 = storeLE021 SOME mem4 0x30008w 0x101w in
    let mem6 = storeLE021 SOME mem5 0x30010w 0x102w in
    storeLE021 SOME mem6 0x30018w 0x103w) vmRootImageExec021”,
 PURE_REWRITE_TAC [vmRootInstall021_def,vmRootImageBase021_def] >>
 conj_tac >- EVAL_TAC >> rpt gen_tac >> strip_tac >> conj_tac
 >- (let val h = ASSUME “i < 148”
         val image = MP (Q.SPEC `i` image_preserved) h
         val base = CONJUNCT1 (MP (Q.SPEC `i` base_install_bytes) h)
         val base = CONJUNCT1 (MP (Q.SPEC `i` base_install_bytes) h)
     in ACCEPT_TAC (TRANS image base) end)
 >- (let val h = ASSUME “i < 148”
         val base = CONJUNCT2 (MP (Q.SPEC `i` base_install_bytes) h)
     in ACCEPT_TAC (base) end));
val fast_install_norm = SIMP_RULE (srw_ss()) [LET_THM] fast_install;

val fastM = “(let mem0 = vmRootImageMem021 in
    let mem1 = storeLE021 SOME mem0 0x20140w 4w in
    let mem2 = storeLE021 SOME mem1 0x20148w 8w in
    let mem3 = storeLE021 SOME mem2 0x20138w 0x30000w in
    let mem4 = storeLE021 SOME mem3 0x30000w 0x100w in
    let mem5 = storeLE021 SOME mem4 0x30008w 0x101w in
    let mem6 = storeLE021 SOME mem5 0x30010w 0x102w in
    storeLE021 SOME mem6 0x30018w 0x103w)”;
val fastRegs = “(let r0 = (1 =+ 0x2222w) (λr:num. 0w:word64) in
    let r1 = (10 =+ 0x20000w) r0 in
    let r2 = (2 =+ 0x8000w) r1 in
    let r3 = (8 =+ 0x8888w) r2 in
    let r4 = (9 =+ 0x9999w) r3 in
    let r5 = (11 =+ 0x1234w) r4 in
    (18 =+ 0x1234w) r5)”;
val fastPC = Parse.Term [QUOTE "0x110c0w"];
val fastExec = Parse.Term [QUOTE "vmRootImageExec021"];
val fastStateTh = SELECT_RULE (Q.SPEC `0x110c0w` (SPECL [fastM,fastRegs] vmRootFastState));
val fastStateTh_norm = SIMP_RULE (srw_ss()) [LET_THM] fastStateTh;
val fastSt = rand (concl (CONJUNCT1 fastStateTh_norm));

val frame_range = prove(
 “!p:word64. 0x110c0w <=+ p /\ p <+ 0x11154w ==>
     32w <=+ p - (0x8000w - 32w)”,
 blastLib.BBLAST_TAC);
val fast_frame_layout = prove(
 “vmRootFrameLayout021 vmRootImageExec021 0x8000w”,
 simp [vmRootFrameLayout021_def,vmRootImageExec021_def,vmRootImageBase021_def,
       WORD_LO,WORD_LS] >>
 gen_tac >> strip_tac >>
 `p - 0x110c0w <+ (148w:word64)` by
   (simp [WORD_LO,EVAL “w2n (148w:word64)”]) >>
 `0x110c0w <=+ 0x110c0w + (p - 0x110c0w) /\
  0x110c0w + (p - 0x110c0w) <+ 0x11154w` by
   (irule image_addr_bound >> first_assum ACCEPT_TAC) >>
 `0x110c0w + (p - 0x110c0w) = p` by wordsLib.WORD_DECIDE_TAC >>
 fs [] >>
 `32w <=+ p - (0x8000w - 32w)` by
   (irule frame_range >> fs []) >>
 fs [WORD_LS]);


val fast_outside = prove(
 “vmRootPrefixFieldsOutsideFrame021 0x8000w 0x20000w”,
 rw [vmRootPrefixFieldsOutsideFrame021_def] >>
 `i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6 \/ i=7` by decide_tac >>
 fs [] >> EVAL_TAC);

val fast_outside_reg_tm =
 mk_comb (mk_comb (Parse.Term [QUOTE "vmRootPrefixFieldsOutsideFrame021"],
   mk_comb (fastRegs,numSyntax.term_of_int 2)),
   mk_comb (fastRegs,numSyntax.term_of_int 10));
val fast_outside_reg = prove(fast_outside_reg_tm,
 simp [LET_THM,combinTheory.UPDATE_def,fast_outside]);

val fast_stack_disjoint_offsets = prove(
 “!off:word64. off <+ (336w:word64) ==>
    32w <=+ (0x20000w + off) - (0x8000w - 32w) /\
    32w <=+ (0x30000w + off) - (0x8000w - 32w)”,
 blastLib.BBLAST_TAC);
val fast_stack_disjoint = prove(
 “vmRootFastStackDisjoint021 0x8000w 0x20000w 0x30000w 8w”,
 PURE_REWRITE_TAC [vmRootFastStackDisjoint021_def,vmRootFrameWrite021_def] >>
 conj_tac
 >- (rpt gen_tac >> strip_tac >>
     `i < 336` by (fs [] >> decide_tac) >>
     `n2w i <+ (336w:word64)` by
       (simp [WORD_LO,w2n_n2w,dimword_64] >> decide_tac) >>
     mp_tac (Q.SPEC `n2w i` fast_stack_disjoint_offsets) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> fs [WORD_LS])
 >- (rpt gen_tac >> strip_tac >>
     `i < 336` by (fs [] >> decide_tac) >>
     `n2w i <+ (336w:word64)` by
       (simp [WORD_LO,w2n_n2w,dimword_64] >> decide_tac) >>
     mp_tac (Q.SPEC `n2w i` fast_stack_disjoint_offsets) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> fs [WORD_LS]));

val fast_layout_reg = prove(
 mk_comb (rator (concl fast_frame_layout),
          mk_comb (fastRegs,numSyntax.term_of_int 2)),
 simp [LET_THM,combinTheory.UPDATE_def,fast_frame_layout]);
val fast_stack_disjoint_reg_tm = list_mk_comb(
 Parse.Term [QUOTE "vmRootFastStackDisjoint021"],
 [mk_comb (fastRegs,numSyntax.term_of_int 2),
  mk_comb (fastRegs,numSyntax.term_of_int 10),
  Parse.Term [QUOTE "0x30000w:word64"], Parse.Term [QUOTE "8w:word64"]]);
val fast_stack_disjoint_reg = prove(fast_stack_disjoint_reg_tm,
 simp [LET_THM,combinTheory.UPDATE_def,fast_stack_disjoint]);

val fast_heap_only = “(let mem4 = storeLE021 SOME m 0x30000w 0x100w in
    let mem5 = storeLE021 SOME mem4 0x30008w 0x101w in
    let mem6 = storeLE021 SOME mem5 0x30010w 0x102w in
    storeLE021 SOME mem6 0x30018w 0x103w)”;
val fast_heap_read0 = prove(
 “!m:word64->word8 option. readLE021 8 ^fast_heap_only 0x30000w = SOME 0x100w”,
 rpt gen_tac >> EVAL_TAC);
val fast_heap_read1 = prove(
 “!m:word64->word8 option. readLE021 8 ^fast_heap_only 0x30008w = SOME 0x101w”,
 rpt gen_tac >> EVAL_TAC);
val fast_heap_read2 = prove(
 “!m:word64->word8 option. readLE021 8 ^fast_heap_only 0x30010w = SOME 0x102w”,
 rpt gen_tac >> EVAL_TAC);
val fast_heap_read3 = prove(
 “!m:word64->word8 option. readLE021 8 ^fast_heap_only 0x30018w = SOME 0x103w”,
 rpt gen_tac >> EVAL_TAC);
val fast_heap_reads = prove(
 “!m:word64->word8 option. !i:num. i < 4 ==>
   readLE021 8 ^fast_heap_only (n2w (8 * i) + 0x30000w) = SOME (n2w (256 + i))”,
 rpt gen_tac >> strip_tac >>
 Cases_on `i` >- (simp [fast_heap_read0] >> TRY EVAL_TAC) >>
 Cases_on `n` >- (simp [fast_heap_read1] >> TRY EVAL_TAC) >>
 Cases_on `n'` >- (simp [fast_heap_read2] >> TRY EVAL_TAC) >>
 Cases_on `n` >- (simp [fast_heap_read3] >> TRY EVAL_TAC) >>
 fs []);

val fast_heap_base = “storeLE021 SOME
  (storeLE021 SOME
    (storeLE021 SOME vmRootImageMem021 0x20140w 4w)
    0x20148w 8w)
  0x20138w 0x30000w”;
val fast_full_heap_reads = prove(
 “!i:num. i < 4 ==> readLE021 8 ^fastM (n2w (8 * i) + 0x30000w) = SOME (n2w (256 + i))”,
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
 rpt gen_tac >> strip_tac >>
 let val h = MP (Q.SPEC `i` (SPEC fast_heap_base fast_heap_reads)) (ASSUME “i < 4”)
     val h = SIMP_RULE (srw_ss()) [LET_THM] h
 in ACCEPT_TAC h end);

val fast_full_heap_reads_std = prove(
 “!i:num. i < 4 ==> readLE021 8 ^fastM (0x30000w + n2w (8 * i)) = SOME (n2w (256 + i))”,
 rpt gen_tac >> strip_tac >>
 let val h = MP (Q.SPEC `i` fast_full_heap_reads) (ASSUME “i < 4”)
     val h = ONCE_REWRITE_RULE [GSYM WORD_ADD_COMM] h
 in ACCEPT_TAC h end);

val vm_root_fast_full_witness = solve "vm_root_fast_full_witness"
 (exists_tac fastM >> exists_tac fastExec >> exists_tac fastRegs >> exists_tac fastSt >>
 simp [fast_full_heap_reads_std] >>
 PURE_REWRITE_TAC [fast_layout_reg,fast_outside_reg,fast_stack_disjoint_reg,fast_install,CONJUNCT1 fastStateTh_norm,CONJUNCT2 fastStateTh_norm] >>
 simp [LET_THM] >> BETA_TAC >>
 PURE_REWRITE_TAC [fast_layout_reg,fast_outside_reg,fast_stack_disjoint_reg,
                   fast_install_norm,
                   CONJUNCT1 fastStateTh_norm,CONJUNCT2 fastStateTh_norm] >>
 simp [fast_layout_reg,fast_outside_reg,fast_stack_disjoint_reg,
       fast_stack_disjoint,
       combinTheory.UPDATE_def,
       fast_frame_layout,bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,NextFetch_def,GPR_def,gpr_def,
       vmRootImageBase021_def,vmRootFieldsLayout021_def,
       fast_outside
       ] >>
 simp [fast_install_norm,fast_install,vmRootImageBase021_def,
       checked_vm_root_image_witness,image_preserved,fast_all_stores_preserve,skip_20138,skip_20140,skip_20148,
       skip_30000,skip_30008,skip_30010,skip_30018,
       WORD_LO,w2n_n2w,dimword_64] >>
 rpt gen_tac >> strip_tac >>
 TRY (rpt gen_tac >> strip_tac >>
      let val h = MP (Q.SPEC `i` fast_full_heap_reads_std) (ASSUME “i < 4”)
          val h = SIMP_RULE (srw_ss()) [LET_THM] h
      in ACCEPT_TAC h end) >> EVAL_TAC);
