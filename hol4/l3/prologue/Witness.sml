local
 val executable = “λp:word64. 16 <= w2n p /\ 4 <= w2n (p - 1224w)”
 val indexFacts = prove(
  “!i:word8. !k:word2.
      let a:word64 = 0x60590w + (w2w i << 4) + w2w k in
      ~(a <+ 0x20000w) /\ ((a - 0x60590w) >>> 4 = w2w i) /\ (a && 3w = w2w k)”,
  simp [LET_THM] >> blastLib.BBLAST_TAC)
 val memory = “λ(f:word64 -> word32) (a:word64).
     if a <+ 0x20000w then ALOOKUP (stackBytes021 ++ selectorBytes021 ++ enterBytes021 ++ epilogueBytes021) a
     else SOME (w2w (f ((a - 0x60590w) >>> 4) >>> (8 * w2n (a && 3w))):word8)”
 val idx = map (fn k => SIMP_RULE (srw_ss() ++ WORD_GROUND_ss) [LET_THM]
    (Q.SPECL [`i`,k] indexFacts)) [`0w`,`1w`,`2w`,`3w`]
 val slot8 = prove(“!f (i:word8). selectorSlot021 (^memory f) (w2w i) (f (w2w i))”,
   rpt gen_tac >> simp [selectorSlot021_def,EVAL “readLE021 4 m a”] >>
   simp idx >> blastLib.BBLAST_TAC)
 val slot = prove(“!f (i:word64). w2n i < 149 ==> selectorSlot021 (^memory f) i (f i)”,
   rpt strip_tac >>
   `w2n i < dimword (:8)` by (pop_assum mp_tac >> EVAL_TAC >> decide_tac) >>

   mp_tac (Q.SPECL [`f`,`n2w (w2n (i:word64)):word8`] slot8) >>
    ASM_SIMP_TAC bool_ss [w2w_def,w2n_n2w,LESS_MOD,n2w_w2n])
 val state = prove(“!m regs. ?st. bareStateL3021 m regs 0x1da40w st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1da40w;
          c_NextFetch := K NONE;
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
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp [])
val stack_example = prove(
 “stackLayout021 ^executable 256w 2048w 16w”,
 simp [stackLayout021_def,stackLive021_def] >>
 gen_tac >> Cases_on `16 <= w2n p` >> simp [] >>
 `p = n2w (w2n p)` by simp [] >>
 `w2n p = 0 \/ w2n p = 1 \/ w2n p = 2 \/ w2n p = 3 \/
  w2n p = 4 \/ w2n p = 5 \/ w2n p = 6 \/ w2n p = 7 \/
  w2n p = 8 \/ w2n p = 9 \/ w2n p = 10 \/ w2n p = 11 \/
  w2n p = 12 \/ w2n p = 13 \/ w2n p = 14 \/ w2n p = 15` by decide_tac >>
 qpat_x_assum `p = n2w _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> gvs [])
 val publication = prove(
 “!p:word64. (^executable p \/ w2n (p - 2048w) < 40 \/ w2n (p - 0x60588w) < 2384 \/
         w2n (p - 0x1da40w) < 62 \/ w2n (p - 0x1da80w) < 8190) ==>
        4 <= w2n (p - 1224w)”,
 gen_tac >> Cases_on `4 <= w2n (p - 1224w)` >> simp [] >>
 `p = n2w (w2n (p - 1224w)) + 1224w` by simp [] >>
 `w2n (p - 1224w) = 0 \/ w2n (p - 1224w) = 1 \/
  w2n (p - 1224w) = 2 \/ w2n (p - 1224w) = 3` by decide_tac >>
 qpat_x_assum `p = n2w _ + _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> gvs [])
 val code = prove(
 “!f. stackCode021 (^memory f) ^executable /\ selectorCode021 (^memory f) ^executable /\
       enterCode021 (^memory f) ^executable /\ epilogueCode021 (^memory f) ^executable /\
       enterLayout021 0w 1224w”, gen_tac >> EVAL_TAC)
 val table = prove(
 “selectorTable021 (^memory (λi. EL (w2n i) selectorArities021))”,
   rewrite_tac [selectorTable021_def] >> rpt strip_tac >>
   mp_tac (Q.SPECL [`λi. EL (w2n i) selectorArities021`,`n2w i`] slot) >>
   simp [w2n_n2w])
in
 val prologue_witness = solve "prologue_witness"
  (rpt gen_tac >>
   `?m ex regs. stackCode021 m ex /\ selectorCode021 m ex /\ enterCode021 m ex /\
      selectorTable021 m /\ stackLayout021 ex (regs 10) (regs 8) (regs 2) /\
      enterLayout021 (regs 2 - 16w) (regs 10 + 968w) /\
      (!p. (ex p \/ w2n (p - regs 8) < 40 \/ w2n (p - 0x60588w) < 2384 \/
         w2n (p - 0x1da40w) < 62 \/ w2n (p - 0x1da80w) < 8190) ==>
          4 <= w2n (p - (regs 10 + 968w))) /\
      regs 11 = selector /\ regs 1 = ret /\ regs 9 = regs 10 /\ epilogueCode021 m ex`
     by (map_every qexists_tac [
       `^memory (λi. EL (w2n i) selectorArities021)`,`^executable`,
       `λi:num. if i = 1 then ret else if i = 2 then 16w else
             if i = 8 then 2048w else if i = 11 then selector else 256w:word64`] >>
       simp [table,code] >> ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (CONJ stack_example publication))) >>
   strip_assume_tac (Q.SPECL [`m`,`regs`] state) >>
   map_every qexists_tac [`m`,`ex`,`regs`,`st`] >> rewrite_tac [prologueEntry021_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)
end;
