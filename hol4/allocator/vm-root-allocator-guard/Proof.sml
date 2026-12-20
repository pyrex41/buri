(* Preserve both guard instruction lists through any one stack save and
   through the nine saves in the specified memory. Execution is separate. *)
val allocator_store_outside = prove(
 “!a p put m v. 8 <= w2n (p - a) ==> storeLE021 put m a v p = m p”,
 rpt gen_tac >> strip_tac >>
 rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs []);
val allocator_guard_byte_bounds = prove(
 “!p b. MEM (p,b) allocatorGuardPrefixBytes021 \/
           MEM (p,b) allocatorNullDelegateBytes021 ==>
   0x4e1f6 <= w2n p /\ w2n p <= 0x4e231”,
 simp [allocatorGuardPrefixBytes021_def,allocatorNullDelegateBytes021_def] >>
 rpt strip_tac >> fs [] >> EVAL_TAC);
val allocator_guard_w2n_add = prove(
 “!(a:word64) k:num. w2n (a + n2w k) = (w2n a + k) MOD (2 ** 64)”,
 simp [word_add_def,w2n_n2w,dimword_64]);
val allocator_guard_address_add = prove(
 “!(a:word64) i j:num. (a + n2w i) + n2w j = a + n2w (i + j)”,
 rpt gen_tac >> metis_tac [GSYM WORD_ADD_ASSOC,word_add_n2w]);
val allocator_guard_w2n_add_nowrap = prove(
 “!(a:word64) k:num. w2n a + k < 2 ** 64 ==>
   w2n (a + n2w k) = w2n a + k”,
 rpt gen_tac >> strip_tac >>
 `a = n2w (w2n a)` by simp [] >>
 `a + n2w k = n2w (w2n a + k)` by metis_tac [word_add_n2w] >>
 `w2n (a + n2w k) = (w2n a + k) MOD dimword (:64)` by simp [w2n_n2w] >>
 `w2n a + k < dimword (:64)` by fs [dimword_64] >>
 simp [LESS_MOD,dimword_64]);
val allocator_guard_store_gap = prove(
 “!(base:word64) (off:num) (p:word64).
   off <= 0x48 /\ 0x4e1f6 <= w2n p /\ w2n p <= 0x4e231 /\
   (0x4e232 <= w2n base \/ w2n (base + 0x50w) <= 0x4e1f6) /\
   w2n base + 0x50 < 2 ** 64 ==>
   8 <= w2n (p - (base + n2w off))”,
 rpt gen_tac >> strip_tac >>
 Cases_on `8 <= w2n (p - (base + n2w off))` >> fs [] >>
 `p = (base + n2w off) + n2w (w2n (p - (base + n2w off)))` by
   (rewrite_tac [n2w_w2n] >> wordsLib.WORD_DECIDE_TAC) >>
 `p = base + n2w (off + w2n (p - (base + n2w off)))` by
   metis_tac [allocator_guard_address_add] >>
 `w2n p = (w2n (base + n2w off) +
           w2n (p - (base + n2w off))) MOD (2 ** 64)` by
   metis_tac [allocator_guard_w2n_add] >>
 `w2n (base + n2w off) = w2n base + off` by
   (irule allocator_guard_w2n_add_nowrap >> fs [dimword_64] >> decide_tac) >>
 `w2n p = (w2n base + off +
           w2n (p - (base + n2w off))) MOD (2 ** 64)` by
   (qpat_x_assum `w2n p = _` mp_tac >> simp []) >>
 `w2n (base + 0x50w) = w2n base + 0x50` by
   (irule allocator_guard_w2n_add_nowrap >> fs []) >>
 `w2n (p - (base + n2w off)) < 8` by fs [] >>
 `off + w2n (p - (base + n2w off)) <= 0x4f` by decide_tac >>
 Cases_on `0x4e232 <= w2n base` >>
 fs [allocator_guard_w2n_add_nowrap,dimword_64] >>
 TRY (qpat_x_assum `w2n p = _ MOD _` mp_tac >>
      `w2n base + off + w2n (p - (base + n2w off)) < 2 ** 64` by
        decide_tac >>
      simp [LESS_MOD] >> Omega.OMEGA_TAC) >>
 TRY (qpat_x_assum `w2n p = _ MOD _` mp_tac >>
      `w2n base + off + w2n (p - (base + n2w off)) < 0x4e1f6` by decide_tac >>
      simp [LESS_MOD] >> Omega.OMEGA_TAC));
val allocator_guard_code_after_store = prove(
 “!m ex (base:word64) off:num value.
   allocatorGuardCode021 m ex /\
   (0x4e232 <= w2n base \/ w2n (base + 0x50w) <= 0x4e1f6) /\
   w2n base + 0x50 < 2 ** 64 /\
   off <= 0x48 ==>
   allocatorGuardCode021 (storeLE021 SOME m (base + n2w off) value) ex”,
 rpt gen_tac >> PURE_REWRITE_TAC [allocatorGuardCode021_def] >>
 DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 conj_tac >> irule allocator_code_congruence021 >> qexists_tac `m` >>
 conj_tac >> TRY (first_assum ACCEPT_TAC) >>
 map_every qx_gen_tac [`p`,`b`] >> strip_tac >>
 irule allocator_store_outside >> irule allocator_guard_store_gap >>
 metis_tac [allocator_guard_byte_bounds]);
val guard_sub_n2w = prove(
 “!sp k. w2n (sp:word64) >= k /\ k < 2 ** 64 ==>
   sp - n2w k = n2w (w2n sp - k)”,
 rpt gen_tac >> strip_tac >>
 `w2n sp - k + k = w2n sp` by Omega.OMEGA_TAC >>
 `n2w (w2n sp - k) + n2w k = sp` by
   metis_tac [word_add_n2w,n2w_w2n] >>
 metis_tac [WORD_ADD_SUB]);

val guard_w2n_sub = prove(
 “!sp k. w2n (sp:word64) >= k /\ k < 2 ** 64 ==>
   w2n (sp - n2w k) = w2n sp - k”,
 rpt gen_tac >> strip_tac >>
 `w2n sp < dimword (:64)` by (irule w2n_lt) >>
 `w2n sp < k + dimword (:64)` by decide_tac >>
 ASM_SIMP_TAC (srw_ss()) [guard_sub_n2w,w2n_n2w,LESS_MOD,dimword_64]);


val guard_code_stack_save = prove(
 “!m ex (sp:word64) k value.
   allocatorGuardCode021 m ex /\ w2n sp >= 80 /\
   (0x4e232 <= w2n (sp - 0x50w) \/ w2n sp <= 0x4e1f6) /\
   8 <= k /\ k <= 80 ==>
   allocatorGuardCode021 (storeLE021 SOME m (sp - n2w k) value) ex”,
 rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 `sp - n2w k = sp - 0x50w + n2w (80 - k)` by
   (`k + (80 - k) = 80` by decide_tac >>
    `n2w k + n2w (80-k) = (0x50w:word64)` by simp [word_add_n2w] >>
    metis_tac [WORD_SUB_PLUS,WORD_SUB_ADD]) >>
 pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
 irule allocator_guard_code_after_store >>
 `w2n (sp - 0x50w) = w2n sp - 80` by
   (irule guard_w2n_sub >> simp []) >>
 `w2n sp < dimword (:64)` by (irule w2n_lt) >>
 fs [WORD_SUB_ADD,dimword_64] >> decide_tac);

val guard_code_saved = prove(
 “!m ex r. allocatorGuardCode021 m ex /\ w2n (r 2) >= 80 /\
   (0x4e232 <= w2n (r 2 - 0x50w) \/ w2n (r 2) <= 0x4e1f6) ==>
   allocatorGuardCode021 (allocatorGuardSavedMem021 m r) ex”,
 rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 PURE_REWRITE_TAC [allocatorGuardSavedMem021_def] >>
 rpt (irule guard_code_stack_save >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >> EVAL_TAC);

val _ = computeLib.add_funs
 [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
  bitstringTheory.v2w_def,bitstringTheory.v2n_def,asImm12_def,asImm20_def];

fun allocatorFetch pc raw len = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [allocatorGuardCode021_def,allocatorGuardPrefixBytes021_def,
     allocatorNullDelegateBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val allocator_null_branch = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ regs 10 = 0w /\
   bareStateL3021 m regs 0x4e1f6w st ==>
   bareStateL3021 m regs 0x4e228w (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e1f6w:word64” “Half 0xc90dw” “2w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 Cases_on `regs 10 = 0w` >> fs [] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xc90dw”,Run_def,
        dfn'BEQ_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
        quiet,changed,timer_fields] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]) >>
 TRY (gvs []));

val allocator_null_move = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\
   bareStateL3021 m regs 0x4e228w st ==>
   bareStateL3021 m ((10 =+ regs 11) regs) 0x4e22aw (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e228w:word64” “Half 0x852ew” “2w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0x852ew”,Run_def,
        dfn'ADD_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val allocator_null_auipc = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\
   bareStateL3021 m regs 0x4e22aw st ==>
   bareStateL3021 m ((6 =+ 0x4d22aw) regs) 0x4e22ew (Next st) /\
   hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e22aw:word64” “riscv$Word 0xfffff317w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0xfffff317w”,Run_def,
        dfn'AUIPC_def,in32BitMode_def,curArch_def,architecture_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]);

val allocator_null_jump = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ regs 6 = 0x4d22aw /\
   bareStateL3021 m regs 0x4e22ew st ==>
   bareStateL3021 m regs 0x4d64ew (Next st) /\ hostFrameL3021 st (Next st)”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e22ew:word64” “riscv$Word 0x42430067w” “4w:word64”) >>
 strip_tac >> fs [bareStateL3021_def,hostFrameL3021_def] >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x42430067w”,Run_def,
        dfn'JALR_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
        write'GPR_def,quiet,changed,write_reg,timer_fields,
        combinTheory.UPDATE_def] @ updates) >>
 TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]) >>
 TRY (gvs []));

val allocator_null_delegation = solve "allocator_null_delegation"
 (rpt gen_tac >> strip_tac >>
  drule_all allocator_null_branch >> strip_tac >>
  drule_all allocator_null_move >> strip_tac >>
  drule_all allocator_null_auipc >> strip_tac >>
  `((6 =+ 0x4d22aw) ((10 =+ r 11) r)) 6 = 0x4d22aw` by
    simp [combinTheory.UPDATE_APPLY] >>
  drule_all allocator_null_jump >> strip_tac >>
  rewrite_tac (FUNPOW_SUC :: map numLib.num_CONV [“4”,“3”,“2”,“1”]) >>
  qpat_x_assum `bareStateL3021 _ _ _ _` (fn th =>
    let val regs_th = List.last (CONJUNCTS
          (SIMP_RULE (srw_ss()) [bareStateL3021_def] th))
    in assume_tac th >> assume_tac (Q.SPEC `10w` regs_th) >>
       assume_tac (Q.SPEC `11w` regs_th) >> assume_tac (Q.SPEC `6w` regs_th)
    end) >>
  gvs [hostFrameL3021_def,combinTheory.UPDATE_def,
       combinTheory.UPDATE_APPLY]);

val allocatorGuardInstalledWitness021 = prove(
 “?m ex. allocatorGuardCode021 m ex”,
 qexists_tac `ALOOKUP (allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >>
 qexists_tac `K T` >>
 simp [allocatorGuardCode021_def, allocatorGuardPrefixBytes021_def,
       allocatorNullDelegateBytes021_def] >> EVAL_TAC);

val allocatorGuardNonhaltedState021 = prove(
 “!m (r:num->word64) pc. ?st:riscv_state.
   bareStateL3021 m r pc st /\ ~st.done”,
 rpt gen_tac >> qexists_tac
  `(ARB:riscv_state) with <| done := F; c_PC := K pc; c_NextFetch := K NONE;
     c_gpr := K (λreg. r (w2n reg));
     c_MCSR := K ((MCSR ARB) with
      <| mtohost := 0w; mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
         mstatus := (MCSR ARB).mstatus with VM := 0w;
         mie := (MCSR ARB).mie with <| STIE := F; SSIE := F; HTIE := F;
            HSIE := F; MTIE := F; MSIE := F |> |>);
     MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
 simp [bareStateL3021_def, maskedL3021_def, PC_def, MCSR_def,
       NextFetch_def, GPR_def, gpr_def] >> rw [] >> simp []);

val _ = solve "allocator_guard_entry_witness"
 (qexists_tac `ALOOKUP (allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >>
  qexists_tac `K T` >>
  qexists_tac `((10 =+ 1w) (K (0w:word64)))` >>
  simp [allocatorGuardCode021_def, allocatorGuardPrefixBytes021_def,
        allocatorNullDelegateBytes021_def, combinTheory.UPDATE_def] >>
  metis_tac [allocatorGuardNonhaltedState021]);

val _ = solve "allocator_nonnull_prefix_reachability_witness"
 (qexists_tac `ALOOKUP (allocatorGuardPrefixBytes021 ++ allocatorNullDelegateBytes021)` >>
  qexists_tac `K T` >>
  qexists_tac `((10 =+ 1w) ((2 =+ 0x100w) (K (0w:word64))))` >>
  simp [allocatorGuardCode021_def, allocatorGuardPrefixBytes021_def,
        allocatorNullDelegateBytes021_def, combinTheory.UPDATE_def] >>
  metis_tac [allocatorGuardNonhaltedState021]);

(* Taken/fallthrough witnesses deliberately wait on the approved nonnull-prefix
   and branch proofs; no extra stack-map premise is introduced here. *)
val _ = solve "allocator_null_branch_witness"
 (strip_assume_tac allocatorGuardInstalledWitness021 >>
  strip_assume_tac (Q.SPECL [`m`,`K (0w:word64)`,`0x4e1f6w`]
    allocatorGuardNonhaltedState021) >>
  qexists_tac `m` >> qexists_tac `ex` >> qexists_tac `K (0w:word64)` >>
  qexists_tac `st` >>
  mp_tac (Q.SPECL [`m`,`ex`,`K (0w:word64)`,`st`] allocator_null_delegation) >>
  impl_tac >- simp [] >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >> simp []);
val mask_nextfetch = prove(
 “!s v. maskedL3021 s ==> maskedL3021 (write'NextFetch v s)”,
 simp [maskedL3021_def,write'NextFetch_def,MCSR_def,combinTheory.UPDATE_def]);
val allocator_size_guard_two_way = solve "allocator_size_guard_two_way"
 (rpt gen_tac >> strip_tac >>
  drule_all (allocatorFetch “0x4e212w:word64” “riscv$Word 0x02c5e063w” “4w:word64”) >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  Cases_on `r 11 <+ r 12` >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x02c5e063w”,Run_def,
         dfn'BLTU_def,asSImm12_def,in32BitMode_def,curArch_def,architecture_def,branchTo_def,
         quiet,changed,timer_fields,mask_nextfetch,
         combinTheory.UPDATE_def] @ updates) >>
  TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n]));

(* These witnesses use the entire reviewed prefix as an explicit premise.
   Neither is registered until the prefix itself has been discharged. *)
fun guardGoal id = #2 (valOf (List.find (fn (name,_) => name = id) goals));
val prefix_goal = guardGoal "allocator_nonnull_prefix_to_size_guard";
fun exit_proof name value =
 let val regs = `((11 =+ ^value) ((2 =+ 0x1000w) ((10 =+ 1w) (K (0w:word64)))))`
 in prove(mk_imp(prefix_goal,guardGoal name),
 DISCH_THEN (fn prefix =>
 strip_assume_tac allocatorGuardInstalledWitness021 >>
 strip_assume_tac (Q.SPECL [`m`,regs,`0x4e1f6w`] allocatorGuardNonhaltedState021) >>
 qexists_tac `m` >> qexists_tac `ex` >> qexists_tac regs >> qexists_tac `st` >>
 mp_tac (Q.SPECL [`m`,`ex`,regs,`st`] prefix) >>
 impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> EVAL_TAC) >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 mp_tac (Q.SPECL [`allocatorGuardSavedMem021 m ^(Parse.Term regs)`,`ex`,
    `allocatorGuardRegs021 ^(Parse.Term regs)`,`FUNPOW Next 14 st`] allocator_size_guard_two_way) >>
 impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
 PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
 DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
 fs [allocatorGuardRegs021_def,combinTheory.UPDATE_APPLY])) end;
fun checked_exit_implication name value =
 let val th = exit_proof name value
     val tag = Thm.tag th
 in if null (hyp th) andalso (Tag.isEmpty tag orelse Tag.isDisk tag)
       andalso aconv (concl th) (mk_imp (prefix_goal,guardGoal name))
    then th else raise Fail ("invalid conditional witness " ^ name)
 end;

val guard_taken_from_prefix = checked_exit_implication
  "allocator_size_guard_taken_witness" “0w:word64”;
val guard_fallthrough_from_prefix = checked_exit_implication
  "allocator_size_guard_fallthrough_witness" “0x7fffffffffffefffw:word64”;
