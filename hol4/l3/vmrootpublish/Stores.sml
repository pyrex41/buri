val pub_preserve = prove(
 “!m ex a x. vmRootPublishCode021 m ex ==>
    0x1111e <= w2n a ==>
    vmRootPublishCode021 (storeLE021 SOME m a x) ex”,
 rpt gen_tac >> simp [vmRootPublishCode021_def,vmRootPublishBytes021_def] >>
 strip_tac >> disch_tac >> simp [] >>
 rpt conj_tac >> rw [storeLE021_def,combinTheory.UPDATE_def] >> gvs [] >>
  (qpat_x_assum `a + _ = _` mp_tac ORELSE qpat_x_assum `_ = a + _` (mp_tac o SYM)) >>
  PURE_REWRITE_TAC [WORD_ADD_EQ_SUB] >> simp [] >> strip_tac >> gvs []);

fun pubStore name pc bits src imm d a value =
 let val fetch = pubFetch pc “riscv$Word ^bits” “4w:word64”
 in solve name
  (rpt gen_tac >> strip_tac >> drule_all fetch >> strip_tac >>
   fs [bareStateL3021_def,hostFrameL3021_def,vmRootHostFrame021_def] >>
   mp_tac (Q.SPECL [`s`,src,imm,d,a,value] sd_frame) >>
   simp [] >> strip_tac >>
   simp ([Next_def,LET_THM,clean_fields,EVAL “Decode ^bits”,asSImm12_def,Run_def,
          quiet,changed,timer_fields,mem_fields] @ updates) >>
   match_mp_tac store_agree >> fs [])
 end;
val pub_first = pubStore "vm_root_publish_first" “0x1110ew:word64” “0x12a43c23w:word32”
 `8w` `312w` `10w` `r 8 + 312w` `r 10`;
val pub_second = pubStore "vm_root_publish_second" “0x11112w:word64” “0x14c43023w:word32”
 `8w` `320w` `12w` `r 8 + 320w` `r 12`;
val pub_final = pubStore "vm_root_publish_final_store" “0x1111aw:word64” “0x01253023w:word32”
 `10w` `0w` `18w` `r 10` `r 18`;
