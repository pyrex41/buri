val raise_sp_align = prove(
 “!sp:word64. sp && 15w = 0w ==> (sp - 48w) && 7w = 0w”,
 gen_tac >> blastLib.BBLAST_TAC);
val raise_disjoint = prove(
 “!ex vm r. raiseFrameLayout021 ex vm (r 2) ==>
    ((2 =+ (r 2 - 48w)) r) 2 && 7w = 0w /\
    (!p. ex p ==> 40 <= w2n (p - (((2 =+ (r 2 - 48w)) r) 2 + 8w)))”,
 rpt gen_tac >> strip_tac >> mp_tac (Q.SPEC `r 2` raise_sp_align) >>
 fs [raiseFrameLayout021_def,combinTheory.UPDATE_def]);

fun frame_inst pat th extra =
 qpat_assum pat (fn asm =>
   let val args = snd (strip_comb (concl asm))
   in mp_tac (SPECL ([hd args,“ex:word64 -> bool”,List.nth(args,1),List.nth(args,3)] @ extra) th) end) >>
 impl_tac >- fs [raiseFrameLayout021_def,combinTheory.UPDATE_def] >>
 strip_tac;

val raise_execution = prove(
“!m ex r st v.
   raiseFrameCode021 m ex /\
   raiseFrameLayout021 ex (r 10) (r 2) /\
   readLE021 8 m (r 10 + 104w) = SOME v /\
   bareStateL3021 m r 0x1c500w st ==>
   let post = FUNPOW Next 10 st in
   let base = raiseFrameBase021 (r 2) in
   let rr = (10 =+ v) ((18 =+ r 11)
             ((9 =+ r 13) ((8 =+ r 10) ((2 =+ base) r)))) in
   bareStateL3021 (raiseFrameMem021 SOME m r) rr 0x1c514w post /\
   post.MEM8 = raiseFrameMem021 I st.MEM8 r /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode”,
 rpt gen_tac >> strip_tac >>
 MAP_EVERY (fn th => drule_all th >> strip_tac)
   [raise_adjust,raise_disjoint,raise_store_ra,raise_store_s0,raise_store_s1,
    raise_store_s2,raise_save_vm,raise_count] >>
 frame_inst `bareStateL3021 _ _ 0x1c50cw _` raise_load [“v:word64”] >>
 MAP_EVERY (fn th => drule_all th >> strip_tac) [raise_save_arg3,raise_save_arg1] >>
 frame_inst `bareStateL3021 _ _ 0x1c512w _` raise_store_message [] >>
 rewrite_tac (FUNPOW_SUC :: CONJUNCT1 FUNPOW ::
    map (numLib.num_CONV o numSyntax.term_of_int) (List.tabulate(10,fn i => i+1))) >>
 fs [LET_THM,hostFrameL3021_def,raiseFrameBase021_def,raiseFrameMem021_def,combinTheory.UPDATE_def] >>
 simp [bareStateL3021_def] >> fs [bareStateL3021_def] >> rw [] >> gvs []);
