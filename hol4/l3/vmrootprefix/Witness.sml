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
local
 val layout = prove(
  “vmRootFrameLayout021 vmRootPrefixExec021 0x8000w”,
  mp_tac (prove(“!p:word64. 0x110c0w <=+ p /\ p <+ 0x110e2w ==>
                     32w <=+ (p - (0x8000w - 32w))”,blastLib.BBLAST_TAC)) >>
  simp [vmRootFrameLayout021_def,vmRootPrefixExec021_def,WORD_LS,WORD_LO])
 val outside = prove(
  “vmRootPrefixFieldsOutsideFrame021 0x8000w 0x4000w”,
  rw [vmRootPrefixFieldsOutsideFrame021_def] >>
  ‘i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7’ by decide_tac >>
  fs [] >> EVAL_TAC)
 fun witness c =
  let val r = `λi:num. if i = 10 then 0x4000w:word64 else if i = 2 then 0x8000w else 0x5200w`
      val m = `storeLE021 SOME (storeLE021 SOME (storeLE021 SOME
        (storeLE021 SOME (storeLE021 SOME (storeLE021 SOME
        (ALOOKUP (vmRootFrameBytes021 ++ vmRootFieldsBytes021 ++ vmRootCapacityBytes021))
        0x4138w 0x5000w) 0x4140w ^c) 0x4148w 3w)
        0x5000w 0x4100w) 0x5008w 0x4200w) 0x5010w 0x4300w`
  in map_every qexists_tac [r,m,`vmRootPrefixExec021`] >>
     strip_assume_tac (Q.SPECL [m,r,`0x110c0w`] vmRootFieldsState) >>
     qexists_tac `st` >> simp [layout,outside] >> EVAL_TAC
  end
in
val _ = solve "vm_root_prefix_count_lt_capacity_witness" (witness “2w:word64”)
val _ = solve "vm_root_prefix_count_eq_capacity_witness" (witness “3w:word64”)
end;
