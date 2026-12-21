open buriL3Arity021Theory;
val _ = computeLib.add_funs [Decode_def,DecodeRVC_def,boolify16_n2w,boolify32_n2w,
                             bitstringTheory.v2w_def,bitstringTheory.v2n_def,
                             asImm12_def,asImm20_def];
fun allocatorMallocFetch pc raw len = prove(
 “!m ex regs st. allocatorMallocCode021 m ex /\ bareStateL3021 m regs ^pc st ==>
    ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
        bareStateL3021 m regs ^pc s /\ hostFrameL3021 st s /\ Skip s = ^len”,
 rpt gen_tac >> strip_tac >>
 qexists_tac `SND (Fetch () (clear_logs () st))` >>
 imp_res_tac fetch_frame >>
 qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
     SIMP_RULE (srw_ss()) [bareStateL3021_def]) >>
 fs [allocatorMallocCode021_def,allocatorMallocPrefixBytes021_def] >>
 qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
 simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
       boolify8_n2w,clean_fields,delta_frame]);

val mask_nextfetch = prove(
 “!s v. maskedL3021 s ==> maskedL3021 (write'NextFetch v s)”,
 simp [maskedL3021_def,write'NextFetch_def,MCSR_def,combinTheory.UPDATE_def]);

val malloc_comparison = solve "allocator_malloc_size_comparison_step"
 (rpt gen_tac >> strip_tac >>
  drule_all (allocatorMallocFetch “0x4d664w:word64”
    “riscv$Word 0x02b56263w” “4w:word64”) >> strip_tac >>
  fs [bareStateL3021_def,hostFrameL3021_def] >>
  Cases_on `r 10 <+ r 11` >>
  simp ([Next_def,LET_THM,clean_fields,EVAL “Decode 0x02b56263w”,Run_def,
         dfn'BLTU_def,asSImm12_def,in32BitMode_def,curArch_def,architecture_def,
         branchTo_def,quiet,changed,timer_fields,mask_nextfetch,
         combinTheory.UPDATE_def] @ updates) >>
  TRY (gen_tac >> Cases_on `r = 0w` >> fs [] >> rw [] >> gvs [] >>
       metis_tac [n2w_w2n]));

(* Save the seven registers in instruction order, then use disjointness
   to reconcile both memory representations with the reviewed layout. *)
local
fun mallocStep pc bits short _ =
 let val (raw,len,decoded) = if short then
      (“Half ^bits”,“2w:word64”,EVAL “DecodeRVC ^bits”)
    else (“riscv$Word ^bits”,“4w:word64”,EVAL “Decode ^bits”)
     val fetch = allocatorMallocFetch pc raw len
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
val malloc_threshold_lui = prove(
 “!m ex regs st. allocatorMallocCode021 m ex /\ bareStateL3021 m regs 0x4d65ew st ==>
   bareStateL3021 m ((11 =+ 0xffffffffffffe000w) regs) 0x4d660w (Next st) /\
   hostFrameL3021 st (Next st)”,
 mallocStep “0x4d65ew:word64” “0x75f9w:word16” true dfn'LUI_def);
val malloc_threshold_addiw = prove(
 “!m ex regs st. allocatorMallocCode021 m ex /\
   bareStateL3021 m ((11 =+ 0xffffffffffffe000w) regs) 0x4d660w st ==>
   bareStateL3021 m ((11 =+ 0xffffffffffffdfffw) regs) 0x4d662w (Next st) /\
   hostFrameL3021 st (Next st)”,
 mallocStep “0x4d660w:word64” “0x35fdw:word16” true dfn'ADDIW_def);
val malloc_threshold_srli = prove(
 “!m ex regs st. allocatorMallocCode021 m ex /\
   bareStateL3021 m ((11 =+ 0xffffffffffffdfffw) regs) 0x4d662w st ==>
   bareStateL3021 m ((11 =+ 0x7fffffffffffefffw) regs) 0x4d664w (Next st) /\
   hostFrameL3021 st (Next st)”,
 mallocStep “0x4d662w:word64” “0x8185w:word16” true dfn'SRLI_def);

val _ = List.app requireClosedStore021 [malloc_threshold_lui,malloc_threshold_addiw,malloc_threshold_srli];

val malloc_threshold_three = prove(
 “!m ex regs st. allocatorMallocCode021 m ex /\ bareStateL3021 m regs 0x4d65ew st ==>
    bareStateL3021 m ((11 =+ 0x7fffffffffffefffw) regs) 0x4d664w
      (Next (Next (Next st))) /\ hostFrameL3021 st (Next (Next (Next st)))”,
 rpt gen_tac >> strip_tac >>
 drule_all malloc_threshold_lui >> strip_tac >>
 drule_all malloc_threshold_addiw >> strip_tac >>
 drule_all malloc_threshold_srli >> strip_tac >>
 conj_tac >- first_assum ACCEPT_TAC >>
 fs [hostFrameL3021_def]);
val _ = requireClosedStore021 malloc_threshold_three;
val stack_store_align = prove(
 “!a:word64. a && 0x07w = 0w ==>
   (a + 0x48w) && 7w = 0w /\ (a + 0x40w) && 7w = 0w /\
   (a + 0x38w) && 7w = 0w /\ (a + 0x30w) && 7w = 0w /\
   (a + 0x28w) && 7w = 0w /\ (a + 0x20w) && 7w = 0w /\
   (a + 0x18w) && 7w = 0w /\ (a + 0x10w) && 7w = 0w /\
   (a + 0x08w) && 7w = 0w”, blastLib.BBLAST_TAC);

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
     val thm = “!m ex regs st. allocatorMallocCode021 m ex /\
       regs 2 && 0x07w = 0w /\ bareStateL3021 m regs ^pc st ==>
       bareStateL3021 (storeLE021 SOME m ^addr ^value) regs ^nextpc (Next st) /\
       (Next st).MEM8 = storeLE021 I st.MEM8 ^addr ^value /\
       (Next st).procID = st.procID /\ (Next st).done = st.done /\
       (Next st).c_ExitCode = st.c_ExitCode /\
       (MCSR (Next st)).mtohost = (MCSR st).mtohost”
 in prove(thm,
    rpt gen_tac >> strip_tac >>
    drule_all (allocatorMallocFetch pc (“Half ^bits”) “2w:word64”) >> strip_tac >>
    imp_res_tac stack_store_align >> fs [bareStateL3021_def,hostFrameL3021_def] >>
    mp_tac (SPECL [“s:riscv_state”,“2w:word5”,imm,src,addr,value] sd_frame) >>
    impl_tac >- (fs [bareStateL3021_def] >> simp [GPR_def,gpr_def]) >> strip_tac >>
    simp ([Next_def,LET_THM,clean_fields,EVAL “DecodeRVC ^bits”,asSImm12_def,Run_def,
           in32BitMode_def,curArch_def,architecture_def,quiet,changed,
           timer_fields,mem_fields,combinTheory.UPDATE_def] @ updates) >>
    match_mp_tac store_agree >> fs [])
 end;

val malloc_stack_adjust = prove(
 “!m ex regs st. allocatorMallocCode021 m ex /\ bareStateL3021 m regs 0x4d64ew st ==>
   bareStateL3021 m ((2 =+ (regs 2 - 0x40w)) regs) 0x4d650w (Next st) /\
   hostFrameL3021 st (Next st)”,
 mallocStep “0x4d64ew:word64” “0x7139w:word16” true dfn'ADDI_def);
val malloc_save_steps = map save_store_step
 [(0x4d650,0xfc06,1,0x38),(0x4d652,0xf822,8,0x30),
  (0x4d654,0xf426,9,0x28),(0x4d656,0xf04a,18,0x20),
  (0x4d658,0xec4e,19,0x18),(0x4d65a,0xe852,20,0x10),
  (0x4d65c,0xe456,21,0x08)];

val malloc_stack_addr = prove(
 “!sp k. 8 <= k /\ k <= 56 ==>
   (sp:word64) - 0x40w + n2w (64-k) = sp - n2w k”,
 rpt gen_tac >> strip_tac >>
 `n2w (64-k) + n2w k = (0x40w:word64)` by
   (`(64-k) + k = 64` by decide_tac >> simp [word_add_n2w]) >>
 metis_tac [WORD_SUB_PLUS,WORD_SUB_ADD]);

val malloc_sub_n2w = prove(
 “!sp k. w2n (sp:word64) >= k /\ k < 2 ** 64 ==>
   sp - n2w k = n2w (w2n sp - k)”,
 rpt gen_tac >> strip_tac >>
 `w2n sp - k + k = w2n sp` by Omega.OMEGA_TAC >>
 `n2w (w2n sp - k) + n2w k = sp` by
   metis_tac [word_add_n2w,n2w_w2n] >>
 metis_tac [WORD_ADD_SUB]);

val malloc_w2n_sub = prove(
 “!sp k. w2n (sp:word64) >= k /\ k < 2 ** 64 ==>
   w2n (sp - n2w k) = w2n sp - k”,
 rpt gen_tac >> strip_tac >>
 `w2n sp < dimword (:64)` by (irule w2n_lt) >>
 `w2n sp < k + dimword (:64)` by decide_tac >>
 ASM_SIMP_TAC (srw_ss()) [malloc_sub_n2w,w2n_n2w,LESS_MOD,dimword_64]);

val malloc_w2n_add = prove(
 “!(a:word64) k. w2n a + k < 2 ** 64 ==>
   w2n (a + n2w k) = w2n a + k”,
 rpt gen_tac >> strip_tac >>
 `a = n2w (w2n a)` by simp [] >>
 `a + n2w k = n2w (w2n a + k)` by metis_tac [word_add_n2w] >>
 `w2n (a + n2w k) = (w2n a + k) MOD dimword (:64)` by
   simp [w2n_n2w] >>
 `w2n a + k < dimword (:64)` by fs [dimword_64] >>
 simp [LESS_MOD,dimword_64]);

val mallocNatFrameRange021 = prove(
 “!a b i:num. a >= 64 /\ b >= 8 /\ b <= 56 /\ i < 8 ==>
   a - b + i >= a - 64 /\ a - b + i < a”,
 rpt gen_tac >> strip_tac >> Omega.OMEGA_TAC);

val mallocSaveAddressInFrame021 = prove(
 “!sp off i.
   w2n (sp:word64) >= 64 /\
   MEM off [8w;16w;24w;32w;40w;48w;56w] /\ i < 8 ==>
   w2n (sp - off + n2w i) >= w2n sp - 64 /\
   w2n (sp - off + n2w i) < w2n sp”,
 rpt gen_tac >> strip_tac >>
 `off = n2w (w2n off)` by simp [n2w_w2n] >>
 `w2n off < 2 ** 64` by
   (`w2n off < dimword (:64)` by (irule w2n_lt) >> simp [dimword_64]) >>
 `w2n sp < 2 ** 64` by
   (`w2n sp < dimword (:64)` by (irule w2n_lt) >> simp [dimword_64]) >>
 `w2n off >= 8 /\ w2n off <= 56` by
   (fs [MEM,w2n_n2w,dimword_64] >> decide_tac) >>
 `w2n sp >= w2n off` by Omega.OMEGA_TAC >>
 `sp - off = sp - n2w (w2n off)` by metis_tac [] >>
 `w2n (sp - n2w (w2n off)) = w2n sp - w2n off` by
   (irule malloc_w2n_sub >> fs [allocatorMallocStackSafe021_def,dimword_64] >> decide_tac) >>
 `w2n (sp - off) = w2n sp - w2n off` by metis_tac [] >>
 `w2n (sp - off) + i < 2 ** 64` by Omega.OMEGA_TAC >>
 `w2n (sp - off + n2w i) = w2n (sp - off) + i` by
   metis_tac [malloc_w2n_add] >>
 `w2n (sp - off + n2w i) = w2n sp - w2n off + i` by
   metis_tac [ADD_ASSOC] >>
 metis_tac [mallocNatFrameRange021]);


val mallocEveryMember021 = prove(
 “!P. !xs. !x. EVERY P xs /\ MEM x xs ==> P x”,
 rpt gen_tac >> PURE_REWRITE_TAC [EVERY_MEM] >>
 DISCH_THEN (fn th => mp_tac (Q.SPEC `x` (CONJUNCT1 th)) >>
                      assume_tac (CONJUNCT2 th)) >> simp []);

val mallocStackBoundaryMember021 = prove(
 “!r p b. allocatorMallocStackSafe021 r /\
   MEM (p,b) allocatorMallocPrefixBytes021 ==>
   w2n p < w2n (r 2 - 0x40w) \/ w2n (r 2) <= w2n p”,
 rpt gen_tac >> strip_tac >>
 qpat_x_assum `allocatorMallocStackSafe021 r` mp_tac >>
 simp [allocatorMallocStackSafe021_def] >>
 PURE_REWRITE_TAC [EVERY_MEM] >>
 DISCH_THEN (fn th =>
   mp_tac (Q.SPEC `(p:word64,b:word8)` (CONJUNCT2 (CONJUNCT2 th)))) >>
 qpat_x_assum `MEM (p,b) allocatorMallocPrefixBytes021` assume_tac >>
 simp []);

val allocatorMallocStackStoreDisjoint021 = prove(
 “!r p b off i.
   allocatorMallocStackSafe021 r /\
   MEM (p,b) allocatorMallocPrefixBytes021 /\
   MEM off [8w;16w;24w;32w;40w;48w;56w] /\ i < 8 ==>
   p <> r 2 - off + n2w i”,
 rpt gen_tac >> strip_tac >>
 `w2n (r 2 - off + n2w i) >= w2n (r 2) - 64 /\
  w2n (r 2 - off + n2w i) < w2n (r 2)` by
    (irule mallocSaveAddressInFrame021 >> fs [allocatorMallocStackSafe021_def]) >>
 `w2n (r 2 - 0x40w) = w2n (r 2) - 64` by
   (irule malloc_w2n_sub >> fs [allocatorMallocStackSafe021_def,dimword_64] >> decide_tac) >>
 `w2n p < w2n (r 2 - 0x40w) \/ w2n (r 2) <= w2n p` by
   metis_tac [mallocStackBoundaryMember021] >>
 `w2n p <> w2n (r 2 - off + n2w i)` by Omega.OMEGA_TAC >>
 metis_tac [w2n_11]);

(* Instructions save x1 first. Both specifications put its write last.
   Build one oriented HOL equality per pair of distinct stack slots. *)
fun mallocSaveOrder021 put mem memTy svars saved =
 let val r = “r:num -> word64”
     val base = “^r 2”
     val offsets = ListPair.zip ([8,16,24,32,40,48,56],[1,8,9,18,19,20,21])
     fun slot (off,reg) =
       let val n = numSyntax.term_of_int off
           val i = numSyntax.term_of_int reg
       in (n,“^base - n2w ^n”,“^r ^i”) end
     val slots = map slot offsets
     val m = mk_var("memory",type_of mem)
     val commute = INST_TYPE [alpha |-> memTy] allocatorGuard_storeLE_commute_function021
     fun swap ((a,pa,va),(b,pb,vb)) =
       let val rule = SPECL [put,m,pa,va,pb,vb] commute
           val sep = prove(fst(dest_imp(concl rule)),
             rpt gen_tac >> strip_tac >> irule allocatorGuard_lane_disjoint021 >> simp [])
       in GEN m (MP rule sep) end
     fun swaps [] = []
       | swaps (h::t) = map (fn x => swap(h,x)) t @ swaps t
     fun store ((_,a,v),prev) = “storeLE021 ^put ^prev ^a ^v”
     val target = mk_eq(foldl store mem slots, rhs(concl saved))
     val th = prove(target,PURE_REWRITE_TAC (swaps slots) >> REFL_TAC)
 in GENL (svars @ [r]) (TRANS th (SYM saved)) end;

val malloc_saved_mem_order021 =
 mallocSaveOrder021 “SOME:word8->word8 option” “m:word64->word8 option”
   “:word8 option” [“m:word64->word8 option”]
   (SPEC_ALL allocatorMallocSavedMem021_def);
val malloc_saved_total_order021 =
 mallocSaveOrder021 “I:word8->word8” “(s:riscv_state).MEM8”
   “:word8” [“s:riscv_state”]
   (SPEC_ALL allocatorMallocSavedTotalMem021_def);
val _ = List.app requireClosedStore021 [malloc_saved_mem_order021,malloc_saved_total_order021];
val malloc_code_save = prove(
 “!m ex r off v. allocatorMallocCode021 m ex /\
   allocatorMallocStackSafe021 r /\
   MEM off [8w;16w;24w;32w;40w;48w;56w] ==>
   allocatorMallocCode021 (storeLE021 SOME m (r 2 - off) v) ex”,
 rpt gen_tac >> PURE_REWRITE_TAC [allocatorMallocCode021_def] >>
 DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 irule allocator_code_congruence021 >> qexists_tac `m` >>
 conj_tac >> TRY (first_assum ACCEPT_TAC) >>
 rpt gen_tac >> strip_tac >>
 irule allocatorGuard_storeLE_outside021 >>
 metis_tac [allocatorMallocStackStoreDisjoint021]);

val adjust = malloc_stack_adjust;
val stores = malloc_save_steps;
val save_code = malloc_code_save;
val threshold = malloc_threshold_three;
val order_mem = malloc_saved_mem_order021;
val order_total = malloc_saved_total_order021;
val _ = List.app requireClosedStore021 (adjust::save_code::stores);
val target = #2 (hd goals);
val ([m,ex,r,st],body) = strip_forall target;
val (pre,post) = dest_imp body;
val [code,safe,initial] = CONJUNCTS (ASSUME pre);
val align = CONJUNCT1 (PURE_REWRITE_RULE [allocatorMallocStackSafe021_def] safe);
val sp = “(^r) 2”;
val regs = “(2 =+ (^sp - 0x40w)) ^r”;
val adjusted = MP (prove(mk_imp(concl align,“^regs 2 && 0x07w = 0w”),
 simp [combinTheory.UPDATE_APPLY] >> blastLib.BBLAST_TAC)) align;
fun advance th mem rs state facts =
 let val inst = SPECL [mem,ex,rs,state] th
     val result = MP inst (LIST_CONJ facts)
     val bs = CONJUNCT1 result
     val rest = PURE_REWRITE_RULE [hostFrameL3021_def] (CONJUNCT2 result)
 in (bs,CONJUNCTS rest) end;
fun next state = “Next ^state”;
val (b1,h1) = advance adjust m r st [code,initial];
fun normalized ths facts = map (PURE_REWRITE_RULE ths) facts;
fun save_one ((th,i),(mem,state,bs,installed,fields,trace)) =
 let
     val n = numSyntax.term_of_int (i*8)
     val idx = numSyntax.term_of_int (List.nth([1,8,9,18,19,20,21],i-1))
     val v = “^r ^idx”
     val address = “^sp - n2w ^n”
     val mem' = “storeLE021 SOME ^mem ^address ^v”
     val offset = numSyntax.term_of_int (64-i*8)
     val rules = [prove(“^regs 2 + n2w ^offset = ^address”,simp [combinTheory.UPDATE_APPLY] >> wordsLib.WORD_DECIDE_TAC),
                  prove(“^regs ^idx = ^v”,simp [combinTheory.UPDATE_APPLY])]
     val (bare,updates) = advance th mem regs state [installed,adjusted,bs]
     val off = “n2w ^n:word64”
     val good = MP (SPECL [mem,ex,r,off,v] save_code)
        (LIST_CONJ [installed,safe,prove(“MEM ^off [8w;16w;24w;32w;40w;48w;56w]”,EVAL_TAC)])
 in (mem',next state,PURE_REWRITE_RULE rules bare,good,normalized (rules @ fields) updates,bare::trace) end;
val (saved,state8,b8,c8,h8,trace8) = foldl save_one (m,next st,b1,code,h1,[b1])
 (ListPair.zip(stores,List.tabulate(7,fn i => i+1)));
val (bare,fields) = advance threshold saved regs state8 [c8,b8];
val final_regs = PURE_REWRITE_RULE [order_mem,GSYM allocatorMallocPrefixRegs021_def] bare;
val final_fields = normalized [order_total] (normalized h8 fields);
val unfold11 = prove(“FUNPOW Next 11 ^st = ^(next(next(next state8)))”,
 PURE_REWRITE_TAC (FUNPOW_SUC::CONJUNCT1 FUNPOW::List.tabulate(11,fn i => numLib.num_CONV (numSyntax.term_of_int(i+1)))) >> simp []);
val code8 = PURE_REWRITE_RULE [order_mem] c8;
val out = TAC_PROOF(([pre],post),
 PURE_REWRITE_TAC [LET_THM,unfold11] >> BETA_TAC >>
 map_every assume_tac (final_regs::code8::final_fields) >>
 rpt conj_tac >> TRY(first_assum ACCEPT_TAC) >> simp []);
val result = GENL [m,ex,r,st] (DISCH pre out);
in
val (ba,ha) = advance malloc_threshold_lui saved regs state8 [c8,b8];
val (bb,hb) = advance malloc_threshold_addiw saved regs (next state8) [c8,ba];
val (bc,hc) = advance malloc_threshold_srli saved regs (next (next state8)) [c8,bb];
val allocator_malloc_prefix_pcs = let
  fun pc th = CONJUNCT1 (PURE_REWRITE_RULE [bareStateL3021_def] th)
  val path = map pc (rev trace8 @ [ba,bb,bc])
  val expected = [“0x4d650w:word64”,“0x4d652w:word64”,“0x4d654w:word64”,
                  “0x4d656w:word64”,“0x4d658w:word64”,“0x4d65aw:word64”,
                  “0x4d65cw:word64”,“0x4d65ew:word64”,“0x4d660w:word64”,
                  “0x4d662w:word64”,“0x4d664w:word64”]
  val actual = map (rhs o concl) path
  val _ = if length path = 11 andalso ListPair.allEq (fn (x,y) => aconv x y) (actual,expected)
          then () else raise Fail "malloc intermediate PC sequence drift"
  val result = GENL [m,ex,r,st] (DISCH pre (LIST_CONJ path))
  val _ = requireClosedStore021 result
 in save_thm ("allocator_malloc_prefix_pcs",result) end;
val malloc_prefix = solve "allocator_malloc_prefix_to_size_compare" (ACCEPT_TAC result);
end;
val allocatorMallocConcreteRegs512021 =
  “λi:num. if i = 2 then 512w else if i = 10 then 512w else 0w:word64”;
val allocatorMallocConcreteRegsEq021 =
  “λi:num. if i = 2 then 512w else if i = 10 then 0x7fffffffffffefffw else 0w:word64”;
val allocatorMallocConcreteMem021 = “ALOOKUP allocatorMallocPrefixBytes021”;
val allocatorMallocConcreteExec021 = “K T:word64 -> bool”;

val allocatorMallocConcreteCode021 = prove(
 “allocatorMallocCode021 ^allocatorMallocConcreteMem021 ^allocatorMallocConcreteExec021”,
 simp [allocatorMallocCode021_def,allocatorMallocPrefixBytes021_def] >> EVAL_TAC);
val allocatorMallocConcreteStack512021 = prove(
 “allocatorMallocStackSafe021 ^allocatorMallocConcreteRegs512021”,
 simp [allocatorMallocStackSafe021_def,allocatorMallocPrefixBytes021_def] >> EVAL_TAC);
val allocatorMallocConcreteStackEq021 = prove(
 “allocatorMallocStackSafe021 ^allocatorMallocConcreteRegsEq021”,
 simp [allocatorMallocStackSafe021_def,allocatorMallocPrefixBytes021_def] >> EVAL_TAC);
val allocatorMallocConcreteR2_512021 = prove(
 “(^allocatorMallocConcreteRegs512021) 2 = 512w”,
 EVAL_TAC);
val allocatorMallocConcreteR10_512021 = prove(
 “(^allocatorMallocConcreteRegs512021) 10 = 512w”,
 EVAL_TAC);
val allocatorMallocConcreteR2_Eq021 = prove(
 “(^allocatorMallocConcreteRegsEq021) 2 = 512w”,
 EVAL_TAC);
val allocatorMallocConcreteR10_Eq021 = prove(
 “(^allocatorMallocConcreteRegsEq021) 10 = 0x7fffffffffffefffw”,
 EVAL_TAC);
val allocatorMallocConcreteComparePc512021 = prove(
 “(if (allocatorMallocPrefixRegs021 ^allocatorMallocConcreteRegs512021) 10 <+
       (allocatorMallocPrefixRegs021 ^allocatorMallocConcreteRegs512021) 11
   then 0x4d688w else 0x4d668w) = 0x4d688w”,
 simp [allocatorMallocPrefixRegs021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC);
val allocatorMallocConcreteComparePcEq021 = prove(
 “(if (allocatorMallocPrefixRegs021 ^allocatorMallocConcreteRegsEq021) 10 <+
       (allocatorMallocPrefixRegs021 ^allocatorMallocConcreteRegsEq021) 11
   then 0x4d688w else 0x4d668w) = 0x4d668w”,
 simp [allocatorMallocPrefixRegs021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC);

val allocatorMallocBareState021 = prove(
 “!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
 rpt gen_tac >> qexists_tac
  `(ARB:riscv_state) with
     <| done := F; c_PC := K pc; c_NextFetch := K NONE;
        c_gpr := K (λreg. regs (w2n reg));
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

fun mallocGoalTerm id = #2 (valOf (List.find (fn (name,_) => name = id) goals));
val allocatorMallocPrefixTerm021 = mallocGoalTerm "allocator_malloc_prefix_to_size_compare";
val allocatorMallocCompareTerm021 = mallocGoalTerm "allocator_malloc_size_comparison_step";
val allocatorMallocWitness512Term021 = mallocGoalTerm "allocator_malloc_size_guard_512_witness";
val allocatorMallocWitnessEqTerm021 = mallocGoalTerm "allocator_malloc_size_guard_equality_witness";

fun mallocAssumeConj tm =
  if is_conj tm then
    let val (a,b) = dest_conj tm
    in CONJ (mallocAssumeConj a) (mallocAssumeConj b) end
  else ASSUME tm;

fun allocatorMallocWitnessEndpoint regs stackSafe r2Th r10Th branchTh prefix checkedCompare =
  (map_every exists_tac
    [allocatorMallocConcreteMem021, allocatorMallocConcreteExec021, regs] >>
  strip_assume_tac (SPECL [allocatorMallocConcreteMem021,regs,
                           Parse.Term [QUOTE "0x4d64ew:word64"]]
                    allocatorMallocBareState021) >>
  qexists_tac `st` >>
  map_every assume_tac [allocatorMallocConcreteCode021,stackSafe,r2Th,r10Th] >>
  ASM_REWRITE_TAC [] >>
  PURE_REWRITE_TAC [LET_THM,numLib.num_CONV “12”,FUNPOW_SUC] >> BETA_TAC >>
  let val state = Parse.Term [QUOTE "st:riscv_state"]
      val prefixInst = SPECL [allocatorMallocConcreteMem021,
                              allocatorMallocConcreteExec021,regs,state] prefix
      val prefixResult = MP prefixInst (mallocAssumeConj (fst (dest_imp (concl prefixInst))))
      val savedMem = mk_comb
        (mk_comb (Parse.Term [QUOTE "allocatorMallocSavedMem021"],
                  allocatorMallocConcreteMem021),regs)
      val prefixRegs = mk_comb
        (Parse.Term [QUOTE "allocatorMallocPrefixRegs021"],regs)
      val mid = Parse.Term [QUOTE "FUNPOW Next 11 st"]
      val cmpInst = SPECL [savedMem,allocatorMallocConcreteExec021,prefixRegs,mid]
                       checkedCompare
      val cmpResult = MP cmpInst (mallocAssumeConj (fst (dest_imp (concl cmpInst))))
  in (strip_assume_tac
       (BETA_RULE (PURE_REWRITE_RULE [LET_THM] prefixResult))) >>
     (strip_assume_tac
       (SIMP_RULE (srw_ss()) [branchTh]
         (BETA_RULE (PURE_REWRITE_RULE [LET_THM] cmpResult)))) >>
     ALL_TAC >>
     (ASM_REWRITE_TAC [])
  end);

val allocatorMallocWitnessesFromChecked021 = prove(
 boolSyntax.mk_imp (allocatorMallocPrefixTerm021,
  boolSyntax.mk_imp (allocatorMallocCompareTerm021,
   boolSyntax.mk_conj (allocatorMallocWitness512Term021,
                       allocatorMallocWitnessEqTerm021))),
 DISCH_TAC >> DISCH_TAC >>
 CONJ_TAC THENL
  [allocatorMallocWitnessEndpoint allocatorMallocConcreteRegs512021
     allocatorMallocConcreteStack512021 allocatorMallocConcreteR2_512021
     allocatorMallocConcreteR10_512021 allocatorMallocConcreteComparePc512021
     (ASSUME allocatorMallocPrefixTerm021)
     (ASSUME allocatorMallocCompareTerm021),
   allocatorMallocWitnessEndpoint allocatorMallocConcreteRegsEq021
     allocatorMallocConcreteStackEq021 allocatorMallocConcreteR2_Eq021
     allocatorMallocConcreteR10_Eq021 allocatorMallocConcreteComparePcEq021
     (ASSUME allocatorMallocPrefixTerm021)
     (ASSUME allocatorMallocCompareTerm021)]);
val _ = if null (hyp allocatorMallocWitnessesFromChecked021) andalso
           (Tag.isEmpty (Thm.tag allocatorMallocWitnessesFromChecked021) orelse
            Tag.isDisk (Thm.tag allocatorMallocWitnessesFromChecked021)) andalso
           aconv (concl allocatorMallocWitnessesFromChecked021)
             (boolSyntax.mk_imp (allocatorMallocPrefixTerm021,
               boolSyntax.mk_imp (allocatorMallocCompareTerm021,
                 boolSyntax.mk_conj (allocatorMallocWitness512Term021,
                                     allocatorMallocWitnessEqTerm021))))
        then () else raise Fail "malloc witness helper was not closed/checked";


val endpoints = MP (MP allocatorMallocWitnessesFromChecked021 malloc_prefix) malloc_comparison;
val _ = solve "allocator_malloc_size_guard_512_witness" (ACCEPT_TAC (CONJUNCT1 endpoints));
val _ = solve "allocator_malloc_size_guard_equality_witness" (ACCEPT_TAC (CONJUNCT2 endpoints));
