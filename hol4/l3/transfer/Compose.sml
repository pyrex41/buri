(* Instantiate each single-step rule with the current partial memory,
   register file and L3 state. Consume the old state fact. *)
fun advance th extra =
 qpat_x_assum `bareStateL3021 _ _ _ _` (fn state =>
 qpat_assum `transferInput021 _ _ _ _ _ _` (fn input =>
 let val args = #2 (strip_comb (concl state))
     val (m,r,s) = (hd args,List.nth(args,1),List.nth(args,3))
     val facts = SIMP_RULE (srw_ss()) [transferInput021_def,transferBytes021_def] input
     val rule = REWRITE_RULE [publicationStep021_def] th
     val step = SPECL ([“sub:bool”,m,“ex:word64 -> bool”,r,s] @ extra) rule
 in mp_tac step >> simp [state,facts,combinTheory.UPDATE_def,publishSite021_def,hostFrameL3021_def,LET_THM] >>
    strip_tac
 end));

fun writeStep th d value =
 advance th [] >>
 qpat_x_assum `transferInput021 _ _ _ _ _ _` (fn input =>
   let val mem = List.nth (#2 (strip_comb (concl input)),1)
   in mp_tac (Q.SPECL [`sub`,`^mem`,`ex`,`regs 8`,`x`,`y`,`regs 9 + ^d`,value] preserve_inputs) >>
      simp [input] >> strip_tac
   end);

val _ = solve "primitive_transfer"
 (rpt gen_tac >> simp [transferLayout021_def,listTheory.EVERY_DEF] >> strip_tac >>
  writeStep checked_store_frame “16w:word64” `regs 8` >>
  advance checked_compute_top [] >>
  writeStep checked_store_top “24w:word64” `regs 8 + 40w` >>
  advance checked_read_first [“x:word64”] >>
  writeStep checked_store_first “56w:word64” `x` >>
  advance checked_read_second [“y:word64”] >>
  writeStep checked_store_second “64w:word64” `y` >>
  advance checked_selector [] >>
  advance checked_link_pc [] >>
  advance checked_link_add [] >>
  advance checked_primitive_jump [] >>
  rewrite_tac (FUNPOW_SUC :: List.tabulate(11, fn i => numLib.num_CONV (numSyntax.term_of_int (i+1)))) >>
  simp [transferMem021_def,transferRegs021_def,combinTheory.UPDATE_def,LET_THM,FUNPOW_SUC]);
