Definition allocatorSizeErrnoCallBytes021_def:
 allocatorSizeErrnoCallBytes021 : (word64 # word8) list =
  [(0x4e216w,0x97w);(0x4e217w,0xf0w);(0x4e218w,0xffw);(0x4e219w,0xffw);
   (0x4e21aw,0xe7w);(0x4e21bw,0x80w);(0x4e21cw,0x00w);(0x4e21dw,0x89w);
   (0x4d668w,0x97w);(0x4d669w,0xf0w);(0x4d66aw,0xffw);(0x4d66bw,0xffw);
   (0x4d66cw,0xe7w);(0x4d66dw,0x80w);(0x4d66ew,0xe0w);(0x4d66fw,0x43w)]
End
Definition allocatorSizeErrnoCallCode021_def:
 allocatorSizeErrnoCallCode021 (m:word64 -> word8 option)
   (ex:word64 -> bool) <=>
   EVERY (\(p,b). m p = SOME b /\ ex p) allocatorSizeErrnoCallBytes021
End

(* Peel the conjunction only to the requested byte range. Each fact comes
   from the original EVERY theorem, with no numerical lookup oracle. *)
local
  val step = REWR_CONV (CONJUNCT2 EVERY_DEF)
  fun extract start count th =
    let fun loop _ 0 _ = []
          | loop n k t =
              let val (hd,tl) = CONJ_PAIR (CONV_RULE step t)
              in if n > 0 then loop (n-1) k tl
                 else SIMP_RULE (srw_ss()) [] hd :: loop 0 (k-1) tl
              end
    in loop start count th end
  val full = SPEC_ALL allocatorSizeFullCode021_def
  val premise = lhs (concl full)
  val [_,re,ma,helper] = CONJUNCTS (EQ_MP full (ASSUME premise))
  val realloc = REWRITE_RULE [allocatorReallocBodyBytes021_def] re
  val malloc = REWRITE_RULE [allocatorMallocBodyBytes021_def] ma
  fun project facts = GEN_ALL (DISCH premise (LIST_CONJ facts))
in
fun reallocRange offset count = project (extract offset count realloc)
fun mallocRange offset count = project (extract offset count malloc)
val realloc_restore_bytes = project (extract 874 22 realloc)
val malloc_restore_bytes = project (extract 40 18 malloc)
val realloc_jump_bytes = project (extract 48 2 realloc)
val errno_sequence_bytes = project (extract 40 8 realloc @ extract 34 6 malloc)
val comparison_bytes = project (extract 0 32 realloc @ extract 50 10 realloc @ extract 0 26 malloc)
val errno_call_bytes = project (extract 32 8 realloc @ extract 26 8 malloc)
val errno_store_bytes = project (extract 46 2 realloc @ extract 36 2 malloc)
end;
val errno_call_code = prove(
 “!m ex. allocatorSizeFullCode021 m ex ==> allocatorSizeErrnoCallCode021 m ex”,
 rpt gen_tac >> strip_tac >> drule errno_call_bytes >>
 simp [allocatorSizeErrnoCallCode021_def,allocatorSizeErrnoCallBytes021_def]);
val errno_store_code = prove(
 “!m ex. allocatorSizeFullCode021 m ex ==>
    m 0x4e224w = SOME 0x90w /\ m 0x4e225w = SOME 0xc1w /\
    m 0x4d672w = SOME 0x0cw /\ m 0x4d673w = SOME 0xc1w”,
 rpt gen_tac >> strip_tac >> drule errno_store_bytes >> simp []);
val compared_from_full = prove(
 “!m ex. allocatorSizeFullCode021 m ex ==> allocatorSizeComparedCode021 m ex”,
 rpt gen_tac >> strip_tac >>
 drule comparison_bytes >> strip_tac >>
 fs [allocatorSizeComparedCode021_def,allocatorGuardCode021_def,
     allocatorMallocCode021_def,allocatorGuardPrefixBytes021_def,
     allocatorNullDelegateBytes021_def,allocatorMallocPrefixBytes021_def] >>
 metis_tac [allocatorSizeFullCode021_def]);
val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected allocator code projection dependency")
 [errno_call_code,errno_store_code,compared_from_full];
val code_list_cong = prove(
 “!m ex m' bytes. EVERY (λ(p,b). m p = SOME b /\ ex p) bytes /\
    (!p. ex p ==> m' p = m p) ==>
    EVERY (λ(p,b). m' p = SOME b /\ ex p) bytes”,
 simp [EVERY_MEM,pairTheory.FORALL_PROD] >> metis_tac []);
val full_code_cong = prove(
 “!m ex m'. allocatorSizeFullCode021 m ex /\ (!p. ex p ==> m' p = m p) ==>
    allocatorSizeFullCode021 m' ex”,
 rpt gen_tac >> PURE_REWRITE_TAC [allocatorSizeFullCode021_def,allocatorReallocEntryCode021_def] >>
 strip_tac >> rpt conj_tac >> irule code_list_cong >> qexists_tac `m` >> simp []);

val offset_identity = prove(
 “!sp x y z:word64. x + y = z ==> sp - x = sp - z + y”,
 rpt gen_tac >> strip_tac >> gvs [] >> blastLib.BBLAST_TAC);
val full_code_save = prove(
 “!m ex sp k v. allocatorSizeFullCode021 m ex /\
    (!i. i < 80 ==> ~ex (sp - 80w + n2w i)) /\ 8 <= k /\ k <= 80 ==>
    allocatorSizeFullCode021 (storeLE021 SOME m (sp - n2w k) v) ex”,
 rpt gen_tac >> strip_tac >>
 irule full_code_cong >> qexists_tac `m` >> simp [] >>
 `sp - n2w k = sp - 80w + n2w (80-k)` by
  (irule offset_identity >> simp [word_add_n2w] >>
   `k + (80-k) = 80` by decide_tac >> simp []) >>
 `!j. j < 8 ==> ~ex (sp - n2w k + n2w j)` by
  (gen_tac >> disch_tac >> qpat_x_assum `!i. _` (qspec_then `80-k+j` mp_tac) >>
   `80-k+j < 80` by decide_tac >>
   qpat_x_assum `sp - n2w k = _` (fn th =>
    PURE_REWRITE_TAC [th,GSYM WORD_ADD_ASSOC,word_add_n2w]) >>
   simp []) >>
 qpat_x_assum `!j. _` (fn th => map_every (fn i =>
   assume_tac (SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) th)))
   (List.tabulate(8,I))) >>
 qpat_x_assum `sp - n2w k = _` kall_tac >>
 simp [storeLE021_def,combinTheory.UPDATE_def] >>
 rpt strip_tac >> rpt (IF_CASES_TAC >> gvs []));

val full_code_saved = prove(
 “!m ex r. allocatorSizeFullCode021 m ex /\
    (!i. i < 80 ==> ~ex (r 2 - 80w + n2w i)) ==>
    allocatorSizeFullCode021 (allocatorGuardSavedMem021 m r) ex /\
    allocatorSizeFullCode021 (allocatorMallocSavedMem021 m r) ex”,
 rpt gen_tac >> strip_tac >>
 PURE_REWRITE_TAC [allocatorGuardSavedMem021_def,allocatorMallocSavedMem021_def] >>
 conj_tac >>
 rpt (irule full_code_save >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >> EVAL_TAC);

val full_code_errno = prove(
 “!m ex a. allocatorSizeFullCode021 m ex /\
    (!i. i < 4 ==> ~ex (a + n2w i)) ==>
    allocatorSizeFullCode021 (allocatorSizeStoreWord4_021 SOME m a 12w) ex”,
 rpt gen_tac >> strip_tac >>
 irule full_code_cong >> qexists_tac `m` >> simp [] >>
 qpat_x_assum `!i. _` (fn th => map_every (fn i =>
   assume_tac (SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) th)))
   (List.tabulate(4,I))) >>
 simp [allocatorSizeStoreWord4_021_def,combinTheory.UPDATE_def] >>
 rpt strip_tac >> rpt (IF_CASES_TAC >> gvs []));
val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected allocator frame dependency")
 [full_code_saved,full_code_errno];
