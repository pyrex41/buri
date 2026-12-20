open intLib;
val _ = solve "call_stack_witness"
 (rpt gen_tac >>
  `?m ex regs y. stackLayout021 ex (regs 9) (regs 8) (regs 2) /\ fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
     reloadFirst021 sub m ex /\ reloadSecond021 sub m ex /\ retagCode021 sub m ex /\
     transferInput021 sub m ex (regs 8) (regs 18) y /\ transferLayout021 sub (regs 8) (regs 9) /\
     stubInput021 m ex /\ EVERY (λd. stubLayout021 (regs 9 + d)) [0w;16w;24w;56w;64w] /\
     regs 18 && 3w = 0w /\ y && 3w = 0w /\ ~fit021 (value021 sub (regs 18) y)`
    by (
   map_every qexists_tac [
    `λa:word64. if w2n a < 8 then SOME (w2w (ret >>> (8 * w2n a)):word8)
                else if 16 <= w2n a /\ w2n a < 24 then SOME (w2w ((0x7ffffffffffffffcw:word64) >>> (8 * (w2n a - 16))):word8)
                else if 24 <= w2n a /\ w2n a < 32 then SOME (w2w (((if sub then 0xfffffffffffffffcw else 4w):word64) >>> (8 * (w2n a - 24))):word8)
                else ALOOKUP
                  ([(0x66196w,0x26w);(0x66197w,0x85w);
              (0x66198w,0x23w);(0x66199w,0xb0w);(0x6619aw,0x34w);(0x6619bw,1w);
              (0x6619cw,0xefw);(0x6619dw,0x70w);(0x6619ew,0x5bw);(0x6619fw,0x8aw)] ++
                   [(entry_pc021 sub + 62w,8w);(entry_pc021 sub + 63w,0x68w);
                    (entry_pc021 sub + 64w,3w);(entry_pc021 sub + 65w,0x33w);
                    (entry_pc021 sub + 66w,0x84w);(entry_pc021 sub + 67w,1w);
                    (entry_pc021 sub + 68w,0x33w);(entry_pc021 sub + 69w,0x65w);
                    (entry_pc021 sub + 70w,0x65w);(entry_pc021 sub + 71w,0w);
                    (entry_pc021 sub + 72w,0x93w);(entry_pc021 sub + 73w,0x72w);
                    (entry_pc021 sub + 74w,0x35w);(entry_pc021 sub + 75w,0w);
                    (entry_pc021 sub + 76w,0x63w);(entry_pc021 sub + 77w,0x86w);
                    (entry_pc021 sub + 78w,2w);(entry_pc021 sub + 79w,8w)] ++
                   MAP (λ(i,b). (entry_pc021 sub + i,b)) (transferBytes021 sub) ++
                   jumpBytes021 sub ++ (if sub then bytesSub021 else bytesAdd021)) a`,
    `λa:word64. 64 <= w2n a`,
    `λi:num. if i = 2 then 64w else if i = 12 then 2w else if i = 18 then 0x7ffffffffffffffcw else if i = 9 then 256w else 0w:word64`,
    `if sub then 0xfffffffffffffffcw else 4w:word64`] >>
   conj_tac >- simp [save_gap] >>
   Cases_on `sub` >> EVAL_TAC >> simp [] >> blastLib.BBLAST_TAC) >>
  map_every qexists_tac [`m`,`ex`,`regs`,`y`,
    `(ARB:riscv_state) with
       <| done := F; c_PC := K (entry_pc021 sub);
          c_NextFetch := K NONE;
          c_gpr := K (λr. regs (w2n r));
          c_MCSR := K ((MCSR ARB) with
             <| mtohost := 0w;
                mcpuid := (MCSR ARB).mcpuid with ArchBase := 2w;
                mstatus := (MCSR ARB).mstatus with VM := 0w;
                mie := (MCSR ARB).mie with
                   <| STIE := F; SSIE := F; HTIE := F;
                      HSIE := F; MTIE := F; MSIE := F |> |>);
          MEM8 := (λa. case m a of SOME b => b | NONE => 0w) |>`] >>
  simp [callEntry021_def,overflowEntry021_def,bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
