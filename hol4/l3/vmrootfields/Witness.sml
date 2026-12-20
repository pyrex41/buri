open buriL3Store021Theory;
val vmRootFieldsState = prove(
 “!m regs pc. ?st. bareStateL3021 m regs pc st /\ ~st.done”,
 rpt gen_tac >> qexists_tac
  `(ARB:riscv_state) with
     <| done := F; c_PC := K pc; c_NextFetch := K NONE;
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
       NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
val vm_root_fields_witness = solve "vm_root_fields_witness"
 (rpt gen_tac >>
  qexists_tac `λr. if r = 10 then 0x4000w else 0w` >>
  qexists_tac `0x4000w:word64` >>
  qexists_tac `storeLE021 SOME
    (storeLE021 SOME
      (storeLE021 SOME (ALOOKUP vmRootFieldsBytes021) 0x4140w root13)
      0x4148w root14)
    0x4138w root10` >>
  qexists_tac `K T` >>
  strip_assume_tac (Q.SPECL
    [`storeLE021 SOME
      (storeLE021 SOME
        (storeLE021 SOME (ALOOKUP vmRootFieldsBytes021) 0x4140w root13)
        0x4148w root14)
      0x4138w root10`,
     `λr. if r = 10 then 0x4000w else 0w`, `0x110ccw`] vmRootFieldsState) >>
  qexists_tac `st` >>
  simp [vmRootFieldsLayout021_def,vmRootFieldsCode021_def,
        vmRootFieldsBytes021_def,readLE021_def,storeLE021_def,
        combinTheory.UPDATE_def] >> EVAL_TAC >> blastLib.BBLAST_TAC);
