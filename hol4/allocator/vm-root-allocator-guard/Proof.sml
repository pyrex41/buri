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

(* Execute the nonnull prologue. Each instruction consumes the previous
   bare state. Each save also requires code preservation and alignment. *)
local
fun allocatorStep pc bits short _ =
 let val (raw,len,decoded) = if short then
      (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
    else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = allocatorFetch pc raw len
 in rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
    fs [bareStateL3021_def,hostFrameL3021_def] >>
    simp ([Next_def,LET_THM,clean_fields,decoded,Run_def,dfn'ADDI_def,
           dfn'ADD_def,dfn'SLLI_def,dfn'BNE_def,dfn'BEQ_def,dfn'BLTU_def,
           dfn'LUI_def,dfn'ADDIW_def,dfn'SRLI_def,dfn'SD_def,asSImm12_def,
           in32BitMode_def,curArch_def,architecture_def,branchTo_def,
           write'GPR_def,quiet,changed,write_reg,timer_fields,
           combinTheory.UPDATE_def] @ updates) >>
    TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >> metis_tac [n2w_w2n])
 end;
val allocator_entry_nonnull = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ regs 10 <> 0w /\
   bareStateL3021 m regs 0x4e1f6w st ==>
   bareStateL3021 m regs 0x4e1f8w (Next st) /\ hostFrameL3021 st (Next st)”,
 allocatorStep “0x4e1f6w:word64” “0xc90dw:word16” true dfn'BEQ_def);
val allocator_stack_adjust = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ bareStateL3021 m regs 0x4e1f8w st ==>
   bareStateL3021 m ((2 =+ (regs 2 - 0x50w)) regs) 0x4e1faw (Next st) /\
   hostFrameL3021 st (Next st)”,
 allocatorStep “0x4e1f8w:word64” “0x715dw:word16” true dfn'ADDI_def);
val mem_fields = prove(
 “!s mem. PC (s with MEM8 := mem) = PC s /\
    NextFetch (s with MEM8 := mem) = NextFetch s /\
    (!r. GPR r (s with MEM8 := mem) = GPR r s) /\
    Skip (s with MEM8 := mem) = Skip s /\
    (maskedL3021 (s with MEM8 := mem) <=> maskedL3021 s) /\
    MCSR (s with MEM8 := mem) = MCSR s”,
 simp [PC_def,NextFetch_def,GPR_def,gpr_def,Skip_def,maskedL3021_def,MCSR_def]);
val sd_frame = prove(
 “!st src imm d a v.
   (MCSR st).mcpuid.ArchBase = 2w /\ (MCSR st).mstatus.VM = 0w /\
   GPR src st + sw2sw imm = a /\ a && 7w = 0w /\ GPR d st = v ==>
   dfn'SD (src,d,imm) st = (st with MEM8 := storeLE021 I st.MEM8 a v)”,
 rpt gen_tac >> strip_tac >>
 ‘((2 >< 0) a :word3) = 0w /\ (w2w ((63 >< 3) a:61 word):word64) << 3 = a’ by
   (qpat_x_assum ‘a && 7w = 0w’ mp_tac >> blastLib.BBLAST_TAC) >>
 fs [WORD_ADD_COMM] >>
 simp [dfn'SD_def,in32BitMode_def,curArch_def,architecture_def,
       translateAddr_def,vmType_def,LET_THM,rawWriteData_def,
       write'MEM_def,storeLE021_def]);
val store_agree = prove(
 “!m mem a v. (!p b. m p = SOME b ==> mem p = b) ==>
   !p b. storeLE021 SOME m a v p = SOME b ==> storeLE021 I mem a v p = b”,
 rpt gen_tac >> strip_tac >> rpt gen_tac >>
 simp [storeLE021_def,combinTheory.UPDATE_def] >>
 rpt (IF_CASES_TAC >> simp []) >> metis_tac []);
val stack_store_align = prove(
 “!a:word64. a && 0x0fw = 0w ==>
   (a + 0x48w) && 7w = 0w /\ (a + 0x40w) && 7w = 0w /\
   (a + 0x38w) && 7w = 0w /\ (a + 0x30w) && 7w = 0w /\
   (a + 0x28w) && 7w = 0w /\ (a + 0x20w) && 7w = 0w /\
   (a + 0x18w) && 7w = 0w /\ (a + 0x10w) && 7w = 0w /\
   (a + 0x08w) && 7w = 0w”, blastLib.BBLAST_TAC);
val allocator_save_ra = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ regs 2 && 0x0fw = 0w /\
   bareStateL3021 m regs 0x4e1faw st ==>
   bareStateL3021 (storeLE021 SOME m (regs 2 + 0x48w) (regs 1)) regs 0x4e1fcw (Next st) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (regs 2 + 0x48w) (regs 1) /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode /\
   (MCSR (Next st)).mtohost = (MCSR st).mtohost”,
 rpt gen_tac >> strip_tac >>
 drule_all (allocatorFetch “0x4e1faw:word64” “Half 0xe486w” “2w:word64”) >> strip_tac >>
 imp_res_tac stack_store_align >>
 fs [bareStateL3021_def,hostFrameL3021_def] >>
 mp_tac (Q.SPECL [`s`,`2w`,`0x48w`,`1w`,`regs 2 + 0x48w`,`regs 1`] sd_frame) >>
 impl_tac >- (fs [bareStateL3021_def] >> simp [GPR_def,gpr_def]) >> strip_tac >>
 simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC 0xe486w”,asSImm12_def,Run_def,
        in32BitMode_def,curArch_def,architecture_def,quiet,changed,
        timer_fields,mem_fields,combinTheory.UPDATE_def] @ updates) >> match_mp_tac store_agree >> fs []);
fun save_store_step (pcn,bitsn,srcn,offn) =
 let val pc = wordsSyntax.mk_word (Arbnum.fromInt pcn,Arbnum.fromInt 64)
     val nextpc = wordsSyntax.mk_word (Arbnum.fromInt (pcn+2),Arbnum.fromInt 64)
     val bits = wordsSyntax.mk_word (Arbnum.fromInt bitsn,Arbnum.fromInt 16)
     val src = wordsSyntax.mk_word (Arbnum.fromInt srcn,Arbnum.fromInt 5)
     val srcIdx = numSyntax.term_of_int srcn
     val imm = wordsSyntax.mk_word (Arbnum.fromInt offn,Arbnum.fromInt 12)
     val disp = wordsSyntax.mk_word (Arbnum.fromInt offn,Arbnum.fromInt 64)
     val addr = “((regs:num -> word64) 2) + ^disp”
     val value = “(regs:num -> word64) ^srcIdx”
     val thm = “!m ex regs st. allocatorGuardCode021 m ex /\
       regs 2 && 0x0fw = 0w /\ bareStateL3021 m regs ^pc st ==>
       bareStateL3021 (storeLE021 SOME m ^addr ^value) regs ^nextpc (Next st) /\
       (Next st).MEM8 = storeLE021 I st.MEM8 ^addr ^value /\
       (Next st).procID = st.procID /\ (Next st).done = st.done /\
       (Next st).c_ExitCode = st.c_ExitCode /\
       (MCSR (Next st)).mtohost = (MCSR st).mtohost”
 in prove(thm,
    rpt gen_tac >> strip_tac >>
    drule_all (allocatorFetch pc (“Half ^bits”) “2w:word64”) >> strip_tac >>
    imp_res_tac stack_store_align >> fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (SPECL [“s:riscv_state”,“2w:word5”,imm,src,addr,value] sd_frame) >>
    impl_tac >- (fs [bareStateL3021_def] >> simp [GPR_def,gpr_def]) >> strip_tac >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^bits”,asSImm12_def,Run_def,
           in32BitMode_def,curArch_def,architecture_def,quiet,changed,
           timer_fields,mem_fields,combinTheory.UPDATE_def] @ updates) >>
    match_mp_tac store_agree >> fs [])
 end;
val allocator_other_saves =
 map save_store_step [(0x4e1fc,0xe0a2,8,0x40),(0x4e1fe,0xfc26,9,0x38),
   (0x4e200,0xf84a,18,0x30),(0x4e202,0xf44e,19,0x28),
   (0x4e204,0xf052,20,0x20),(0x4e206,0xec56,21,0x18),
   (0x4e208,0xe85a,22,0x10),(0x4e20a,0xe45e,23,0x08)];
val allocator_threshold_lui = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\ bareStateL3021 m regs 0x4e20cw st ==>
   bareStateL3021 m ((12 =+ 0xffffffffffffe000w) regs) 0x4e20ew (Next st) /\
   hostFrameL3021 st (Next st)”,
 allocatorStep “0x4e20cw:word64” “0x7679w:word16” true dfn'LUI_def);
val allocator_threshold_addiw = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\
   bareStateL3021 m ((12 =+ 0xffffffffffffe000w) regs) 0x4e20ew st ==>
   bareStateL3021 m ((12 =+ 0xffffffffffffdfffw) regs) 0x4e210w (Next st) /\
   hostFrameL3021 st (Next st)”,
 allocatorStep “0x4e20ew:word64” “0x367dw:word16” true dfn'ADDIW_def);
val allocator_threshold_srli = prove(
 “!m ex regs st. allocatorGuardCode021 m ex /\
   bareStateL3021 m ((12 =+ 0xffffffffffffdfffw) regs) 0x4e210w st ==>
   bareStateL3021 m ((12 =+ 0x7fffffffffffefffw) regs) 0x4e212w (Next st) /\
   hostFrameL3021 st (Next st)”,
 allocatorStep “0x4e210w:word64” “0x8205w:word16” true dfn'SRLI_def);

val entry = allocator_entry_nonnull;
val adjust = allocator_stack_adjust;
val save_ra = allocator_save_ra;
val [store_0,store_1,store_2,store_3,store_4,store_5,store_6,store_7] = allocator_other_saves;
val lui = allocator_threshold_lui;
val addiw = allocator_threshold_addiw;
val srli = allocator_threshold_srli;
val save_code = guard_code_stack_save;
val order_mem = allocatorGuard_saved_mem_order_unconditional021;
val order_total = allocatorGuard_saved_total_mem_order_unconditional021;
val _ = List.app requireClosedStore021 [order_mem,order_total];
val stores = [save_ra,store_0,store_1,store_2,store_3,store_4,store_5,store_6,store_7];
val target = prefix_goal;
val ([m,ex,r,st],body) = strip_forall target;
val (pre,post) = dest_imp body;
val [code,nz,align,lower,sep,initial] = CONJUNCTS (ASSUME pre);
val sp = “(^r) 2”;
val regs = “(2 =+ (^sp - 0x50w)) ^r”;
val adjusted = MP (prove(mk_imp(concl align,“^regs 2 && 0x0fw = 0w”),
 simp [combinTheory.UPDATE_APPLY] >> blastLib.BBLAST_TAC)) align;
fun advance th mem rs state facts =
 let val inst = SPECL [mem,ex,rs,state] th
     val result = MP inst (LIST_CONJ facts)
     val bs = CONJUNCT1 result
     val rest = PURE_REWRITE_RULE [hostFrameL3021_def] (CONJUNCT2 result)
 in (bs,CONJUNCTS rest) end;
fun next state = “Next ^state”;
val (b1,h1) = advance entry m r st [code,nz,initial];
val (b2,h2) = advance adjust m r (next st) [code,b1];
fun normalized ths facts = map (PURE_REWRITE_RULE ths) facts;
fun save_one ((th,i),(mem,state,bs,installed,fields,trace)) =
 let
     val n = numSyntax.term_of_int (i*8)
     val idx = numSyntax.term_of_int (List.nth([1,8,9,18,19,20,21,22,23],i-1))
     val v = “^r ^idx”
     val address = “^sp - n2w ^n”
     val mem' = “storeLE021 SOME ^mem ^address ^v”
     val offset = numSyntax.term_of_int (80-i*8)
     val rules = [prove(“^regs 2 + n2w ^offset = ^address”,simp [combinTheory.UPDATE_APPLY] >> wordsLib.WORD_DECIDE_TAC),
                  prove(“^regs ^idx = ^v”,simp [combinTheory.UPDATE_APPLY])]
     val (bare,updates) = advance th mem regs state [installed,adjusted,bs]
     val good = MP (SPECL [mem,ex,sp,n,v] save_code)
        (LIST_CONJ [installed,lower,sep,prove(“8 <= ^n”,EVAL_TAC),prove(“^n <= 80”,EVAL_TAC)])
 in (mem',next state,PURE_REWRITE_RULE rules bare,good,normalized (rules @ fields) updates,bare::trace) end;
val (mem9,state9,b9,c9,h9,trace9) = foldl save_one (m,next(next st),b2,code,normalized h1 h2,[b2,b1])
 (ListPair.zip(stores,List.tabulate(9,fn i => i+1)));
val (ba,ha) = advance lui mem9 regs state9 [c9,b9];
val (bb,hb) = advance addiw mem9 regs (next state9) [c9,ba];
val (bc,hc) = advance srli mem9 regs (next(next state9)) [c9,bb];
val final_regs = PURE_REWRITE_RULE [order_mem,GSYM allocatorGuardRegs021_def] bc;
val final_fields = normalized [order_total] (normalized (normalized (normalized h9 ha) hb) hc);
val unfold14 = prove(“FUNPOW Next 14 ^st = ^(next(next(next state9)))”,
 PURE_REWRITE_TAC (FUNPOW_SUC::CONJUNCT1 FUNPOW::List.tabulate(14,fn i => numLib.num_CONV (numSyntax.term_of_int(i+1)))) >> simp []);
val regread = List.last (CONJUNCTS (PURE_REWRITE_RULE [bareStateL3021_def] final_regs));
val code9 = PURE_REWRITE_RULE [order_mem] c9;
val out = TAC_PROOF(([pre],post),
 PURE_REWRITE_TAC [LET_THM,unfold14] >> BETA_TAC >>
 map_every assume_tac (final_regs::code9::regread::final_fields) >>
 rpt conj_tac >> TRY(first_assum ACCEPT_TAC) >>
 simp [allocatorGuardRegs021_def,combinTheory.UPDATE_APPLY]);
val result = GENL [m,ex,r,st] (DISCH pre out);
in
val allocator_nonnull_prefix_pcs = let
  fun pc th = CONJUNCT1 (PURE_REWRITE_RULE [bareStateL3021_def] th)
  val path = map pc (rev trace9 @ [ba,bb,bc])
  val _ = if length path = 14 then () else raise Fail "missing prefix state"
  val result = GENL [m,ex,r,st] (DISCH pre (LIST_CONJ path))
  val _ = requireClosedStore021 result
 in save_thm ("allocator_nonnull_prefix_pcs",result) end;
val checked_prefix = solve "allocator_nonnull_prefix_to_size_guard" (ACCEPT_TAC result);
end;
val _ = solve "allocator_size_guard_taken_witness"
 (ACCEPT_TAC (MP guard_taken_from_prefix checked_prefix));
val _ = solve "allocator_size_guard_fallthrough_witness"
 (ACCEPT_TAC (MP guard_fallthrough_from_prefix checked_prefix));

(* Preserve intermediate states for the first-return proof. *)
val _ = save_thm ("checked_allocator_null_delegation_pcs", prove(
 “!m ex regs st.
   allocatorGuardCode021 m ex /\ regs 10 = 0w /\
   bareStateL3021 m regs 0x4e1f6w st ==>
   bareStateL3021 m regs 0x4e228w (Next st) /\
   bareStateL3021 m ((10 =+ regs 11) regs) 0x4e22aw (Next (Next st)) /\
   bareStateL3021 m ((6 =+ 0x4d22aw) ((10 =+ regs 11) regs)) 0x4e22ew
     (Next (Next (Next st))) /\
   bareStateL3021 m ((6 =+ 0x4d22aw) ((10 =+ regs 11) regs)) 0x4d64ew
     (Next (Next (Next (Next st))))”,
 (rpt gen_tac >> strip_tac >>
  `bareStateL3021 m regs 0x4e228w (Next st)` by
    metis_tac [allocator_null_branch] >>
  `bareStateL3021 m ((10 =+ regs 11) regs) 0x4e22aw (Next (Next st))` by
    metis_tac [allocator_null_move] >>
  `bareStateL3021 m ((6 =+ 0x4d22aw) ((10 =+ regs 11) regs)) 0x4e22ew
      (Next (Next (Next st)))` by metis_tac [allocator_null_auipc] >>
  `((6 =+ 0x4d22aw) ((10 =+ regs 11) regs)) 6 = 0x4d22aw` by
    simp [combinTheory.UPDATE_APPLY] >>
  `bareStateL3021 m ((6 =+ 0x4d22aw) ((10 =+ regs 11) regs)) 0x4d64ew
      (Next (Next (Next (Next st))))` by metis_tac [allocator_null_jump] >>
  simp [])));
