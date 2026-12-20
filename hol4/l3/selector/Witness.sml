local
 val indexFacts = prove(
  “!i:word8. !k:word2.
      let a:word64 = 0x60590w + (w2w i << 4) + w2w k in
      ~(a <+ 0x20000w) /\ ((a - 0x60590w) >>> 4 = w2w i) /\ (a && 3w = w2w k)”,
  simp [LET_THM] >> blastLib.BBLAST_TAC)
 val memory = “λ(f:word64 -> word32) (a:word64).
     if a <+ 0x20000w then ALOOKUP selectorBytes021 a
     else SOME (w2w (f ((a - 0x60590w) >>> 4) >>> (8 * w2n (a && 3w))):word8)”
 val code = prove(“!f. selectorCode021 (^memory f) (K T)”,gen_tac >> EVAL_TAC)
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
 val state = prove(“!m regs. ?st. bareStateL3021 m regs 0x1da46w st /\ ~st.done”,
   rpt gen_tac >> qexists_tac
    `(ARB:riscv_state) with
       <| done := F; c_PC := K 0x1da46w;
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
 val _ = solve "selector_witness"
  (rpt gen_tac >>
   strip_assume_tac (Q.SPECL [`^memory (K raw)`,`regs`] state) >>
   map_every qexists_tac [`^memory (K raw)`,`K T`,`st`] >>
   rewrite_tac [code] >> ASM_REWRITE_TAC [] >>
   strip_tac >> mp_tac (Q.SPECL [`K raw`,`regs 11`] slot) >> simp [])
 val _ = solve "selector_table_witness"
  (gen_tac >>
   strip_assume_tac (Q.SPECL [`^memory (λi. EL (w2n i) selectorArities021)`,`regs`] state) >>
   map_every qexists_tac [`^memory (λi. EL (w2n i) selectorArities021)`,`K T`,`st`] >>
   ASM_REWRITE_TAC [code,selectorTable021_def] >> rpt strip_tac >>
   mp_tac (Q.SPECL [`λi. EL (w2n i) selectorArities021`,`n2w i`] slot) >>
   simp [w2n_n2w])
end;
