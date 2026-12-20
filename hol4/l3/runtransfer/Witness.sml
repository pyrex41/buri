local
 val indexFacts = prove(
  “!i:word8. !k:word2.
      let a:word64 = 0x5d5a0w + (w2w i << 2) + w2w k in
      ~(a <+ 0x20000w) /\ (a && 3w = w2w k)”,
  simp [LET_THM] >> blastLib.BBLAST_TAC)
 val memory = “λ(raw:word32) (x:word64) (y:word64) (a:word64).
     if a <+ 0x20000w then
       if a <+ 64w then SOME (w2w (x >>> (8 * (w2n a - 56))):word8)
       else if a <+ 72w then SOME (w2w (y >>> (8 * (w2n a - 64))):word8)
       else ALOOKUP (runSelectorBytes021 ++ runTransferBytes021) a
     else SOME (w2w (raw >>> (8 * w2n (a && 3w))):word8)”
 val code = prove(“!raw x y. runSelectorCode021 (^memory raw x y) (K T) /\
     runTransferCode021 (^memory raw x y) (K T) /\
     runTransferArgs021 (^memory raw x y) 0w x y”,
    rpt gen_tac >> EVAL_TAC >> blastLib.BBLAST_TAC)
 val idx = map (fn k => SIMP_RULE (srw_ss() ++ WORD_GROUND_ss) [LET_THM]
    (Q.SPECL [`i`,k] indexFacts)) [`0w`,`1w`,`2w`,`3w`]
 val slot8 = prove(“!raw x y (i:word8). runSlot021 (^memory raw x y) (w2w i) raw”,
   rpt gen_tac >> simp [runSlot021_def,EVAL “readLE021 4 m a”] >>
   simp idx >> blastLib.BBLAST_TAC)
 val slot = prove(“!raw x y (i:word64). w2n i < 149 ==> runSlot021 (^memory raw x y) i raw”,
   rpt strip_tac >>
   `w2n i < dimword (:8)` by (pop_assum mp_tac >> EVAL_TAC >> decide_tac) >>
   mp_tac (Q.SPECL [`raw`,`x`,`y`,`n2w (w2n (i:word64)):word8`] slot8) >>
    ASM_SIMP_TAC bool_ss [w2w_def,w2n_n2w,LESS_MOD,n2w_w2n])
 val state = prove(“!m regs. ?st. bareStateL3021 m regs 0x1daacw st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1daacw;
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
in
 val _ = solve "run_transfer_witness"
  (rpt gen_tac >> strip_tac >>
   qabbrev_tac `regs = λn:num. if n = 11 then i else if n = 12 then 148w else 0w:word64` >>
   strip_assume_tac (Q.SPECL [`^memory raw x y`,`runSelectorRegs021 regs raw`] state) >>
   map_every qexists_tac [`^memory raw x y`,`K T`,`regs`,`st`] >>
   strip_assume_tac (Q.SPECL [`raw`,`x`,`y`] code) >>
   imp_res_tac slot >>
   ASM_REWRITE_TAC [] >> fs [Abbr `regs`])
end;
