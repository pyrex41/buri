(* Both inputs use the exact threshold. An address-sorted union of
   executable bytes gives a single consistent memory map. The low
   stack and errno slots are mapped outside the executable region. *)
local
val size_stack_bounds = prove(
 “!i:num. i < 80 ==>
   w2n ((0x2000w:word64) - 80w + n2w i) = 8112 + i /\
   w2n ((0x3000w:word64) - 164w + n2w i) = 12124 + i”,
 rpt strip_tac >>
 PURE_REWRITE_TAC [EVAL “(0x2000w:word64) - 80w”,EVAL “(0x3000w:word64) - 164w”,
                   word_add_n2w,w2n_n2w,dimword_64] >>
 irule LESS_MOD >> decide_tac);
val size_stack_low = prove(
 “!i:num. i < 80 ==>
   w2n ((0x2000w:word64) - 80w + n2w i) < 0x40000 /\
   w2n ((0x3000w:word64) - 164w + n2w i) < 0x40000”,
 rpt strip_tac >> imp_res_tac size_stack_bounds >> decide_tac);
val size_frame_disjoint = prove(
 “!i j:num. i < 4 /\ j < 80 ==>
   (0x3000w:word64) - 164w + n2w i <> 0x2000w - 80w + n2w j”,
 rpt gen_tac >> strip_tac >>
 `i < 80` by decide_tac >> imp_res_tac size_stack_bounds >>
 CCONTR_TAC >> fs [] >> decide_tac);
val witness_state = prove(“!m r pc. ?st. bareStateL3021 m r pc st /\ ~st.done”,
 rpt gen_tac >> qexists_tac
  `(ARB:riscv_state) with <| done := F; c_PC := K pc; c_NextFetch := K NONE;
     c_gpr := K (λx. r (w2n x));
     c_MCSR := K ((MCSR ARB) with
       <| mtohost := 0w;
          mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
          mstatus := (MCSR ARB).mstatus with VM := 0w;
          mie := (MCSR ARB).mie with
             <| STIE := F; SSIE := F; HTIE := F; HSIE := F; MTIE := F; MSIE := F |> |>);
     MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>` >>
 simp [bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
       NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);

val size_pre = prove(
 “!m ex r. allocatorSizeFullCode021 m ex /\
   (!p. m p <> NONE) /\ (!p. w2n p < 0x40000 ==> ~ex p) /\
   r 1 = 0x110fcw /\ r 2 = 0x2000w /\ r 4 = 0x3000w ==>
   allocatorSizeFailurePre021 m ex r /\
   allocatorMallocStackSafe021 ((10 =+ r 11) ((6 =+ 0x4d22aw) r))”,
 rpt gen_tac >> strip_tac >>
 `!i. i < 80 ==> ~ex (0x2000w - 80w + n2w i) /\
                 ~ex (0x3000w - 164w + n2w i)` by
    metis_tac [size_stack_low] >>
 `allocatorSizeStackSeparate021 r` by
  (fs [allocatorSizeStackSeparate021_def,allocatorSizeFullCode021_def,
       EVERY_MEM,pairTheory.FORALL_PROD] >>
   rpt strip_tac >> metis_tac []) >>
 simp [allocatorSizeFailurePre021_def,allocatorSizeStackWritable021_def,
       allocatorSizeErrnoSlotSafe021_def,allocatorMallocStackSafe021_def,
       allocatorMallocPrefixBytes021_def,combinTheory.UPDATE_APPLY] >>
 fs [] >> rpt strip_tac >> TRY (`i < 80` by decide_tac) >>
 metis_tac [SIMP_RULE (srw_ss()) [] size_frame_disjoint]);
val byte_order = prove(
 “irreflexive (λ(a:word64) b. w2n a < w2n b) /\
  transitive (λ(a:word64) b. w2n a < w2n b)”,
 simp [relationTheory.irreflexive_def,relationTheory.transitive_def] >>
 metis_tac [LESS_TRANS]);
val install_sorted_bytes = prove(
 “!xs:(word64 # word8) list.
   sorting$SORTED (λa b. w2n a < w2n b) (MAP FST xs) /\
   EVERY (λ(p,b). 0x40000 <= w2n p) xs ==>
   ?m ex. EVERY (λ(p,b). m p = SOME b /\ ex p) xs /\
          (!p. m p <> NONE) /\ (!p. w2n p < 0x40000 ==> ~ex p)”,
 rpt gen_tac >> strip_tac >>
 `ALL_DISTINCT (MAP FST xs)` by
  (match_mp_tac (MATCH_MP sortingTheory.SORTED_ALL_DISTINCT byte_order) >>
   first_assum ACCEPT_TAC) >>
 qexists_tac `λp. SOME (THE (ALOOKUP xs p))` >>
 qexists_tac `λp. 0x40000 <= w2n p` >>
 fs [EVERY_MEM,pairTheory.FORALL_PROD] >>
 rpt strip_tac >>
 imp_res_tac alistTheory.ALOOKUP_ALL_DISTINCT_MEM >> fs [] >> metis_tac []);
val full_code_exists = prove(
 “?m ex. allocatorSizeFullCode021 m ex /\
         (!p. m p <> NONE) /\ (!p. w2n p < 0x40000 ==> ~ex p)”,
 mp_tac (Q.SPEC `allocatorSizeErrnoHelperBytes021 ++ allocatorMallocBodyBytes021 ++
                 allocatorReallocEntryBytes021 ++ allocatorReallocBodyBytes021`
                install_sorted_bytes) >>
 impl_tac >-
   (PURE_REWRITE_TAC [allocatorSizeErrnoHelperBytes021_def,allocatorMallocBodyBytes021_def,
                     allocatorReallocEntryBytes021_def,allocatorReallocBodyBytes021_def] >>
    EVAL_TAC) >>
 simp [EVERY_APPEND,allocatorSizeFullCode021_def,allocatorReallocEntryCode021_def] >>
 metis_tac []);
 fun witness ptr =
  let val regs = “(11 =+ allocatorSizeLimitWord021)
    ((10 =+ ^ptr) ((4 =+ 0x3000w) ((2 =+ 0x2000w)
      ((1 =+ 0x110fcw) (K (0w:word64)))))) : num -> word64”
  in
   strip_assume_tac full_code_exists >>
   qexists_tac `m` >> qexists_tac `ex` >> qexists_tac `^regs` >>
   strip_assume_tac (Q.SPECL [`m`,`^regs`,`0x4e1eew`] witness_state) >>
   qexists_tac `st` >>
   mp_tac (Q.SPECL [`m`,`ex`,`^regs`] size_pre) >>
   impl_tac >- simp [combinTheory.UPDATE_APPLY] >>
   strip_tac >> simp [combinTheory.UPDATE_APPLY]
  end
in
 val _ = solve "allocator_size_nonnull_oversized_entry_witness" (witness “1w:word64”)
 val _ = solve "allocator_size_null_oversized_entry_witness" (witness “0w:word64”)
end;
