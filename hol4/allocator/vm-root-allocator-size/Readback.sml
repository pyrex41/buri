val size_readLE8_ext = prove(
 “!m n (a:word64). (!i. i < 8 ==> m (a + n2w i) = n (a + n2w i)) ==>
   readLE021 8 (\p. SOME (m p)) a = readLE021 8 (\p. SOME (n p)) a”,
 rpt gen_tac >> strip_tac >>
 qpat_x_assum `!i. i < 8 ==> _` (fn h =>
   simp (EVAL “readLE021 8 (λp. SOME (m p)) a” :: EVAL “readLE021 8 (λp. SOME (n p)) a” ::
     [EVAL “n2w 0:word64”,EVAL “n2w 1:word64”,EVAL “n2w 2:word64”,
      EVAL “n2w 3:word64”,EVAL “n2w 4:word64”,EVAL “n2w 5:word64”,
      EVAL “n2w 6:word64”,EVAL “n2w 7:word64”] @
     map (fn i => SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) h))
       [0,1,2,3,4,5,6,7])));

val size_storeLE_read_same = prove(
 “!m (a:word64) x. readLE021 8 (\p. SOME (storeLE021 I m a x p)) a = SOME x”,
 simp [EVAL “readLE021 8 (λp. SOME (storeLE021 I m a x p)) a”,storeLE021_def,combinTheory.UPDATE_def] >>
 blastLib.BBLAST_TAC >> simp [] >> blastLib.BBLAST_TAC);

val size_storeLE_outside = prove(
 “!put m (a:word64) v p. (!i. i < 8 ==> p <> a + n2w i) ==>
   storeLE021 put m a v p = m p”,
 rpt gen_tac >> strip_tac >>
 qpat_x_assum `!i. i < 8 ==> _` (fn h =>
   ASM_SIMP_TAC (srw_ss())
    ([storeLE021_def,combinTheory.UPDATE_def,EVAL “n2w 1:word64”,
      EVAL “n2w 2:word64”,EVAL “n2w 3:word64”,EVAL “n2w 4:word64”,
      EVAL “n2w 5:word64”,EVAL “n2w 6:word64”,EVAL “n2w 7:word64”] @
     map (fn i => SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) h))
       [0,1,2,3,4,5,6,7])));

val size_storeLE_read_skip = prove(
 “!m (a b:word64) x.
   (!i j. i < 8 /\ j < 8 ==> a + n2w i <> b + n2w j) ==>
   readLE021 8 (\p. SOME (storeLE021 I m b x p)) a = readLE021 8 (\p. SOME (m p)) a”,
 rpt gen_tac >> strip_tac >>
 `!j. j < 8 ==> storeLE021 I m b x (a + n2w j) = m (a + n2w j)` by
  (rpt strip_tac >> irule size_storeLE_outside >> metis_tac []) >>
 match_mp_tac size_readLE8_ext >> first_assum ACCEPT_TAC);

val size_word4_outside = prove(
 “!m (a:word64) x p. (!i. i < 4 ==> p <> a + n2w i) ==>
   allocatorSizeStoreWord4_021 I m a x p = m p”,
 rpt gen_tac >> strip_tac >>
 qpat_x_assum `!i. i < 4 ==> _` (fn h =>
  ASM_SIMP_TAC (srw_ss())
   ([allocatorSizeStoreWord4_021_def,combinTheory.UPDATE_def,
     EVAL “n2w 0:word64”,EVAL “n2w 1:word64”,EVAL “n2w 2:word64”,
     EVAL “n2w 3:word64”,WORD_ADD_0,word_add_n2w] @
    map (fn i => SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int i) h))
      [0,1,2,3])));

val size_word4_read_skip = prove(
 “!m (a b:word64) x.
   (!i j. i < 4 /\ j < 8 ==> b + n2w i <> a + n2w j) ==>
   readLE021 8 (\p. SOME (allocatorSizeStoreWord4_021 I m b x p)) a =
     readLE021 8 (\p. SOME (m p)) a”,
 rpt gen_tac >> strip_tac >>
 `!j. j < 8 ==>
    allocatorSizeStoreWord4_021 I m b x (a + n2w j) = m (a + n2w j)` by
  (rpt strip_tac >> irule size_word4_outside >> metis_tac []) >>
 match_mp_tac size_readLE8_ext >> first_assum ACCEPT_TAC);

fun size_total_skip (i,j) =
 let fun disp n = wordsSyntax.mk_word(Arbnum.fromInt n,Arbnum.fromInt 64)
     val b = disp i and a = disp j
 in prove(
 “!m base x. readLE021 8
      (λp. SOME (storeLE021 I m (base - ^b) x p)) (base - ^a) =
    readLE021 8 (λp. SOME (m p)) (base - ^a)”,
 simp [EVAL “readLE021 8 (λp. SOME (m p)) a”,
       storeLE021_def,combinTheory.UPDATE_def]) end;

val size_stack_offsets = [8,16,24,32,40,48,56,64,72];
val size_stack_skips = List.concat (map (fn i =>
  map (fn j => size_total_skip (i,j))
    (List.filter (fn j => i <> j) size_stack_offsets)) size_stack_offsets);

val guard_saved_readbacks = prove(
 “!s r. readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x08w) = SOME (r 1) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x10w) = SOME (r 8) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x18w) = SOME (r 9) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x20w) = SOME (r 18) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x28w) = SOME (r 19) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x30w) = SOME (r 20) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x38w) = SOME (r 21) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x40w) = SOME (r 22) /\
   readLE021 8 (λp. SOME (allocatorGuardSavedTotalMem021 s r p)) (r 2 - 0x48w) = SOME (r 23)”,
 rpt gen_tac >> rpt conj_tac >>
 PURE_REWRITE_TAC [allocatorGuardSavedTotalMem021_def] >>
 PURE_REWRITE_TAC size_stack_skips >> PURE_REWRITE_TAC [size_storeLE_read_same] >> simp []);

val malloc_saved_readbacks = prove(
 “!s r. readLE021 8 (λp. SOME (allocatorMallocSavedTotalMem021 s r p)) (r 2 - 0x08w) = SOME (r 1) /\
   readLE021 8 (λp. SOME (allocatorMallocSavedTotalMem021 s r p)) (r 2 - 0x10w) = SOME (r 8) /\
   readLE021 8 (λp. SOME (allocatorMallocSavedTotalMem021 s r p)) (r 2 - 0x18w) = SOME (r 9) /\
   readLE021 8 (λp. SOME (allocatorMallocSavedTotalMem021 s r p)) (r 2 - 0x20w) = SOME (r 18) /\
   readLE021 8 (λp. SOME (allocatorMallocSavedTotalMem021 s r p)) (r 2 - 0x28w) = SOME (r 19) /\
   readLE021 8 (λp. SOME (allocatorMallocSavedTotalMem021 s r p)) (r 2 - 0x30w) = SOME (r 20) /\
   readLE021 8 (λp. SOME (allocatorMallocSavedTotalMem021 s r p)) (r 2 - 0x38w) = SOME (r 21)”,
 rpt gen_tac >> rpt conj_tac >>
 PURE_REWRITE_TAC [allocatorMallocSavedTotalMem021_def] >>
 PURE_REWRITE_TAC size_stack_skips >> PURE_REWRITE_TAC [size_storeLE_read_same] >> simp []);

val size_frame_byte_eq = prove(
 “!r:num->word64 off k j. off + k = 80 ==>
   r 2 - n2w off + n2w j = r 2 - 80w + n2w (k + j)”,
 rpt gen_tac >> strip_tac >>
 `r 2 - n2w off = r 2 - 80w + n2w k` by
   (irule offset_identity >> simp [word_add_n2w] >> decide_tac) >>
 qpat_x_assum `r 2 - n2w off = _` (fn th =>
   PURE_REWRITE_TAC [th,GSYM WORD_ADD_ASSOC,word_add_n2w]) >> simp []);

val size_errno_slot_frame_neq = prove(
 “!m ex r i j. allocatorSizeErrnoSlotSafe021 m ex r /\
   i < 4 /\ j < 80 ==>
   r 4 - 164w + n2w i <> r 2 - 80w + n2w j”,
 rpt gen_tac >> strip_tac >>
 fs [allocatorSizeErrnoSlotSafe021_def] >> metis_tac []);

val size_errno_disjoint_frame = prove(
 “!m ex r off k. allocatorSizeFailurePre021 m ex r /\
   off + k = 80 /\ k + 8 <= 80 ==>
   !i j. i < 4 /\ j < 8 ==>
     r 4 - 164w + n2w i <> r 2 - n2w off + n2w j”,
 rpt gen_tac >> strip_tac >> gen_tac >> gen_tac >> disch_tac >>
 `k + j < 80` by decide_tac >>
 `allocatorSizeErrnoSlotSafe021 m ex r` by fs [allocatorSizeFailurePre021_def] >>
 mp_tac (Q.SPECL [`m`,`ex`,`r`,`i`,`k+j`] size_errno_slot_frame_neq) >>
 impl_tac >- fs [] >>
 mp_tac (Q.SPECL [`r`,`off`,`k`,`j`] size_frame_byte_eq) >>
 impl_tac >- fs [] >>
 DISCH_THEN (fn th => PURE_REWRITE_TAC [th]) >> simp []);

val size_errno_store_preserves_read = prove(
 “!m ex r mem off k value. allocatorSizeFailurePre021 m ex r /\
   off + k = 80 /\ k + 8 <= 80 /\
   readLE021 8 (λp. SOME (mem p)) (r 2 - n2w off) = SOME value ==>
   readLE021 8
     (λp. SOME (allocatorSizeStoreWord4_021 I mem (r 4 - 164w) 12w p))
     (r 2 - n2w off) = SOME value”,
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`m`,`ex`,`r`,`off`,`k`] size_errno_disjoint_frame) >>
 impl_tac >- simp [] >>
 DISCH_THEN (fn th => PURE_REWRITE_TAC [MP (Q.SPECL
   [`mem`,`r 2 - n2w off`,`r 4 - 164w`,`12w`] size_word4_read_skip) th]) >>
 first_assum ACCEPT_TAC);

val guard_errno_saved_readbacks = prove(
 “!m ex s r. allocatorSizeFailurePre021 m ex r ==>
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x08w) = SOME (r 1) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x10w) = SOME (r 8) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x18w) = SOME (r 9) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x20w) = SOME (r 18) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x28w) = SOME (r 19) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x30w) = SOME (r 20) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x38w) = SOME (r 21) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x40w) = SOME (r 22) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorGuardSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x48w) = SOME (r 23)”,
 rpt gen_tac >> strip_tac >> rpt conj_tac THENL [
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`8`,`72`,`r 1`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`16`,`64`,`r 8`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`24`,`56`,`r 9`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`32`,`48`,`r 18`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`40`,`40`,`r 19`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`48`,`32`,`r 20`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`56`,`24`,`r 21`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`64`,`16`,`r 22`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorGuardSavedTotalMem021 s r`,`72`,`8`,`r 23`] size_errno_store_preserves_read) >> simp [guard_saved_readbacks])]);

val malloc_errno_saved_readbacks = prove(
 “!m ex s r. allocatorSizeFailurePre021 m ex r ==>
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorMallocSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x08w) = SOME (r 1) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorMallocSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x10w) = SOME (r 8) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorMallocSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x18w) = SOME (r 9) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorMallocSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x20w) = SOME (r 18) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorMallocSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x28w) = SOME (r 19) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorMallocSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x30w) = SOME (r 20) /\
   readLE021 8 (λp. SOME (allocatorSizeStoreWord4_021 I
     (allocatorMallocSavedTotalMem021 s r) (r 4 - 164w) 12w p)) (r 2 - 0x38w) = SOME (r 21)”,
 rpt gen_tac >> strip_tac >> rpt conj_tac THENL [
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorMallocSavedTotalMem021 s r`,`8`,`72`,`r 1`] size_errno_store_preserves_read) >> simp [malloc_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorMallocSavedTotalMem021 s r`,`16`,`64`,`r 8`] size_errno_store_preserves_read) >> simp [malloc_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorMallocSavedTotalMem021 s r`,`24`,`56`,`r 9`] size_errno_store_preserves_read) >> simp [malloc_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorMallocSavedTotalMem021 s r`,`32`,`48`,`r 18`] size_errno_store_preserves_read) >> simp [malloc_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorMallocSavedTotalMem021 s r`,`40`,`40`,`r 19`] size_errno_store_preserves_read) >> simp [malloc_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorMallocSavedTotalMem021 s r`,`48`,`32`,`r 20`] size_errno_store_preserves_read) >> simp [malloc_saved_readbacks]),
  (mp_tac (Q.SPECL [`m`,`ex`,`r`,`allocatorMallocSavedTotalMem021 s r`,`56`,`24`,`r 21`] size_errno_store_preserves_read) >> simp [malloc_saved_readbacks])]);

(* Forwarding changes x6 and, on the malloc path, x10. Neither register
   belongs to the saved frame. *)
val guard_saved_forward = prove(
 “!s r. allocatorGuardSavedTotalMem021 s ((6 =+ 0x4e1eew) r) =
        allocatorGuardSavedTotalMem021 s r”,
 simp [allocatorGuardSavedTotalMem021_def,combinTheory.UPDATE_APPLY]);
val malloc_saved_forward = prove(
 “!s r. allocatorMallocSavedTotalMem021 s ((10 =+ r 11) ((6 =+ 0x4d22aw) r)) =
        allocatorMallocSavedTotalMem021 s r”,
 simp [allocatorMallocSavedTotalMem021_def,combinTheory.UPDATE_APPLY]);
val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected allocator readback dependency")
 [guard_errno_saved_readbacks,malloc_errno_saved_readbacks,
  guard_saved_forward,malloc_saved_forward];

(* Recover the caller's saved registers from the actual memory after the
   errno write. The two epilogues have different stack frame sizes. *)
local
 fun slot frame i =
   let fun w n = wordsSyntax.mk_word (Arbnum.fromInt n,Arbnum.fromInt 64)
       val off = w (8*(i+1))
       val disp = w (frame-8*(i+1))
   in SUBGOAL_THEN
       “(regs:num -> word64) 2 + ^disp = (r:num -> word64) 2 - ^off” assume_tac
      >- (qpat_x_assum `regs 2 = _` (fn th => PURE_REWRITE_TAC [th]) >>
          wordsLib.WORD_DECIDE_TAC) >>
      SUBGOAL_THEN “7w && ((r:num -> word64) 2 - ^off) = 0w” assume_tac
      >- (qpat_x_assum `r 2 && 0xfw = 0w` mp_tac >> blastLib.BBLAST_TAC)
   end
 fun recover frame readbacks path =
   let val count = frame div 8 - 1
       fun saved i =
         let val idx = numSyntax.term_of_int (List.nth ([1,8,9,18,19,20,21,22,23],i))
         in mk_var ("saved" ^ Int.toString i,“:word64”) |-> “(r:num -> word64) ^idx” end
       val inst = INST ((“m:word64 -> word8 option” |-> “mem:word64 -> word8 option”)::
                        List.tabulate (count,saved)) (SPEC_ALL path)
   in rpt gen_tac >> strip_tac >>
      mp_tac (Q.SPECL [`m`,`ex`,`initial`,`r`] readbacks) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      `r 1 = 0x110fcw /\ r 2 && 0xfw = 0w` by fs [allocatorSizeFailurePre021_def] >>
      EVERY (List.tabulate (count,slot frame)) >>
      mp_tac inst >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                   qpat_x_assum `regs 2 = _` kall_tac >> ASM_REWRITE_TAC []) >>
      PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> strip_tac >>
      qpat_x_assum `bareStateL3021 _ _ _ (Next _)`
        (strip_assume_tac o PURE_REWRITE_RULE [bareStateL3021_def]) >>
      fs [combinTheory.UPDATE_APPLY,WORD_SUB_ADD]
   end
in
val malloc_restored_registers = prove(
 “!m ex r initial mem regs st.
    allocatorSizeFailurePre021 m ex r /\
    allocatorSizeFullCode021 mem ex /\
    bareStateL3021 mem regs 0x4d676w st /\
    regs 2 = r 2 - 64w /\
    regs 10 = 0w /\
    regs 22 = r 22 /\
    regs 23 = r 23 /\
    regs 24 = r 24 /\
    regs 25 = r 25 /\
    regs 26 = r 26 /\
    regs 27 = r 27 /\
    st.MEM8 = allocatorSizeStoreWord4_021 I (allocatorMallocSavedTotalMem021 initial r) (r 4 - 164w) 12w ==>
    let post = Next (Next (Next (Next (Next (Next (Next (Next (Next (st))))))))) in
    PC (Next (st)) = 0x4d678w /\
    PC (Next (Next (st))) = 0x4d67aw /\
    PC (Next (Next (Next (st)))) = 0x4d67cw /\
    PC (Next (Next (Next (Next (st))))) = 0x4d67ew /\
    PC (Next (Next (Next (Next (Next (st)))))) = 0x4d680w /\
    PC (Next (Next (Next (Next (Next (Next (st))))))) = 0x4d682w /\
    PC (Next (Next (Next (Next (Next (Next (Next (st)))))))) = 0x4d684w /\
    PC (Next (Next (Next (Next (Next (Next (Next (Next (st))))))))) = 0x4d686w /\
    PC post = r 1 /\
    GPR 10w post = 0w /\
    GPR 1w post = r 1 /\
    GPR 2w post = r 2 /\
    GPR 8w post = r 8 /\
    GPR 9w post = r 9 /\
    GPR 18w post = r 18 /\
    GPR 19w post = r 19 /\
    GPR 20w post = r 20 /\
    GPR 21w post = r 21 /\
    GPR 22w post = r 22 /\
    GPR 23w post = r 23 /\
    GPR 24w post = r 24 /\
    GPR 25w post = r 25 /\
    GPR 26w post = r 26 /\
    GPR 27w post = r 27 /\
    hostFrameL3021 st post”,
 recover 64 malloc_errno_saved_readbacks malloc_return_path);

val realloc_restored_registers = prove(
 “!m ex r initial mem regs st.
    allocatorSizeFailurePre021 m ex r /\
    allocatorSizeFullCode021 mem ex /\
    bareStateL3021 mem regs 0x4e560w st /\
    regs 2 = r 2 - 80w /\
    regs 10 = 0w /\
    regs 24 = r 24 /\
    regs 25 = r 25 /\
    regs 26 = r 26 /\
    regs 27 = r 27 /\
    st.MEM8 = allocatorSizeStoreWord4_021 I (allocatorGuardSavedTotalMem021 initial r) (r 4 - 164w) 12w ==>
    let post = Next (Next (Next (Next (Next (Next (Next (Next (Next (Next (Next (st))))))))))) in
    PC (Next (st)) = 0x4e562w /\
    PC (Next (Next (st))) = 0x4e564w /\
    PC (Next (Next (Next (st)))) = 0x4e566w /\
    PC (Next (Next (Next (Next (st))))) = 0x4e568w /\
    PC (Next (Next (Next (Next (Next (st)))))) = 0x4e56aw /\
    PC (Next (Next (Next (Next (Next (Next (st))))))) = 0x4e56cw /\
    PC (Next (Next (Next (Next (Next (Next (Next (st)))))))) = 0x4e56ew /\
    PC (Next (Next (Next (Next (Next (Next (Next (Next (st))))))))) = 0x4e570w /\
    PC (Next (Next (Next (Next (Next (Next (Next (Next (Next (st)))))))))) = 0x4e572w /\
    PC (Next (Next (Next (Next (Next (Next (Next (Next (Next (Next (st))))))))))) = 0x4e574w /\
    PC post = r 1 /\
    GPR 10w post = 0w /\
    GPR 1w post = r 1 /\
    GPR 2w post = r 2 /\
    GPR 8w post = r 8 /\
    GPR 9w post = r 9 /\
    GPR 18w post = r 18 /\
    GPR 19w post = r 19 /\
    GPR 20w post = r 20 /\
    GPR 21w post = r 21 /\
    GPR 22w post = r 22 /\
    GPR 23w post = r 23 /\
    GPR 24w post = r 24 /\
    GPR 25w post = r 25 /\
    GPR 26w post = r 26 /\
    GPR 27w post = r 27 /\
    hostFrameL3021 st post”,
 recover 80 guard_errno_saved_readbacks realloc_return_path);

val _ = List.app (fn th =>
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected restored-register dependency")
 [malloc_restored_registers,realloc_restored_registers];
end;
