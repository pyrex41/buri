open intLib;
local
 val text = “text:word8 list”
 val executable = “λp:word64. 65536 <= w2n p \/ (360 <= w2n p /\ w2n p < 368)”
 val indexFacts = prove(
  “!i:word8. !k:word2.
      let a:word64 = 0x60590w + (w2w i << 4) + w2w k in
      ~(a <+ 0x10000w) /\ a <+ 0x65000w /\ ~(a <+ 0x20000w) /\ ~(a <+ 0x5d5a0w) /\ ~(a <+ 0x60000w) /\
      ((a - 0x60590w) >>> 4 = w2w i) /\ (a && 3w = w2w k)”,
  simp [LET_THM] >> blastLib.BBLAST_TAC)
 val memory = “λ(f:word64 -> word32) (image:word8 list) (jump:word8 list) (base:word64 -> word8 option) (a:word64).
     if a <+ 0x10000w \/ ~(a <+ 0x65000w) then (if 360 <= w2n a /\ w2n a < 368 then SOME 0w else base a)
     else if a <+ 0x20000w then
       (if w2n (a - 0x1da80w) < 8190 then SOME (EL (w2n (a - 0x1da80w)) image)
        else if w2n (a - 0x1c500w) < 278 then SOME (EL (w2n (a - 0x1c500w)) raiseWithProjection021) else ALOOKUP (stackBytes021 ++ selectorBytes021 ++ enterBytes021 ++ epilogueBytes021) a)
     else if a <+ 0x5d5a0w then SOME (EL (w2n (a - 0x5940aw)) ^text)
     else if a <+ 0x60000w then SOME (EL (w2n (a - 0x5d5a0w)) jump)
     else SOME (w2w (f ((a - 0x60590w) >>> 4) >>> (8 * w2n (a && 3w))):word8)”
 val idx = map (fn k => SIMP_RULE (srw_ss() ++ WORD_GROUND_ss) [LET_THM]
    (Q.SPECL [`i`,k] indexFacts)) [`0w`,`1w`,`2w`,`3w`]
 val slot8 = prove(“!f image jump base (i:word8). selectorSlot021 (^memory f image jump base) (w2w i) (f (w2w i))”,
   rpt gen_tac >> simp [selectorSlot021_def,EVAL “readLE021 4 m a”] >>
   simp idx >> blastLib.BBLAST_TAC)
 val slot = prove(“!f image jump base (i:word64). w2n i < 149 ==> selectorSlot021 (^memory f image jump base) i (f i)”,
   rpt strip_tac >>
   `w2n i < dimword (:8)` by (pop_assum mp_tac >> EVAL_TAC >> decide_tac) >>

   mp_tac (Q.SPECL [`f`,`image`,`jump`,`base`,`n2w (w2n (i:word64)):word8`] slot8) >>
    ASM_SIMP_TAC bool_ss [w2w_def,w2n_n2w,LESS_MOD,n2w_w2n])
 val table = prove(
 “!image jump base. selectorTable021 (^memory (λi. EL (w2n i) selectorArities021) image jump base)”,
   rewrite_tac [selectorTable021_def] >> rpt strip_tac >>
   mp_tac (Q.SPECL [`λi. EL (w2n i) selectorArities021`,`image`,`jump`,`base`,`n2w i`] slot) >>
   simp [w2n_n2w])
 val code = prove(
 “!f image jump base. stackCode021 (^memory f image jump base) ^executable /\
       selectorCode021 (^memory f image jump base) ^executable /\
       enterCode021 (^memory f image jump base) ^executable /\
       epilogueCode021 (^memory f image jump base) ^executable”, rpt gen_tac >> EVAL_TAC)
 val range = prove(
 “!p:word64. p - 0x1da80w <+ 8190w ==>
       ~(p <+ 0x10000w) /\ p <+ 0x65000w /\ p <+ 0x20000w”,
 blastLib.BBLAST_TAC)
 val helper = prove(
 “!image jump base. LENGTH image = 8190 ==>
   helperImage021 image (^memory (λi. EL (w2n i) selectorArities021) image jump base) ^executable”,
 rpt gen_tac >> strip_tac >> simp [helperImage021_def,code,table] >>
 gen_tac >> mp_tac (Q.SPEC `p` range) >> simp [WORD_LO] >> rpt strip_tac >> gvs [])
 val jumpRange = prove(
 “!p:word64. p - 0x5d5a0w <+ 596w ==>
       ~(p <+ 0x10000w) /\ p <+ 0x65000w /\ ~(p <+ 0x20000w) /\ ~(p <+ 0x5d5a0w) /\ p <+ 0x60000w”,
 blastLib.BBLAST_TAC)
 val jumpData = prove(
 “!image jump base. LENGTH jump = 596 ==>
   runTable021 jump (^memory (λi. EL (w2n i) selectorArities021) image jump base)”,
 rpt gen_tac >> strip_tac >> simp [runTable021_def] >>
 gen_tac >> mp_tac (Q.SPEC `p` jumpRange) >> simp [WORD_LO] >> rpt strip_tac >> gvs [])
 val textRange = prove(
 “!p:word64. p - 0x5940aw <+ 17w ==>
       ~(p <+ 0x10000w) /\ p <+ 0x65000w /\ ~(p <+ 0x20000w) /\ p <+ 0x5d5a0w”,
 blastLib.BBLAST_TAC)
 val handlerRange = prove(
 “!p:word64. p - 0x1c500w <+ 278w ==>
       ~(p <+ 0x10000w) /\ p <+ 0x65000w /\ p <+ 0x20000w /\ ~(p - 0x1da80w <+ 8190w)”,
 blastLib.BBLAST_TAC)
in
 val handlerInstalled = prove(
 “!f image jump base. raiseInstall021 raiseWithProjection021 (^memory f image jump base) ^executable”,
 rpt gen_tac >>
 simp [raiseInstall021_def,raiseProjectionBase021_def,checked_locked_projection_slices] >>
 gen_tac >> strip_tac >>
 mp_tac (Q.SPEC `0x1c500w + n2w i` handlerRange) >>
 simp [WORD_LO,w2n_n2w,dimword_64] >>
 `i MOD 18446744073709551616 = i` by (irule LESS_MOD >> decide_tac) >>
 simp [] >> rpt strip_tac >> gvs [])
 val joint_model = prove(
 “!sub image table ret. LENGTH image = 8190 /\ TAKE 20 image = runPrefix021 /\ LENGTH table = 596 ==>
    ?m ex regs y st. raiseInstall021 raiseWithProjection021 m ex /\
      raiseFrameLayout021 ex (regs 9) (regs 2 - 192w) /\
      readLE021 8 m (regs 9 + 104w) = SOME 0w /\
      (!i:num. i < 8 ==> m (regs 9 + 104w + n2w i) = SOME 0w /\ ex (regs 9 + 104w + n2w i)) /\ runLiveEntry021 sub image table m ex regs y ret st /\
     regs 2 && 15w = 0w /\ ~st.done /\
     (!p:word64. w2n (p - 0x5940aw) < 17 ==>
          m p = SOME (EL (w2n (p - 0x5940aw)) ^text) /\ ex p)”,
 rpt gen_tac >> strip_tac >>
  `?m ex regs y. raiseInstall021 raiseWithProjection021 m ex /\
      raiseFrameLayout021 ex (regs 9) (regs 2 - 192w) /\
      readLE021 8 m (regs 9 + 104w) = SOME 0w /\
      (!i:num. i < 8 ==> m (regs 9 + 104w + n2w i) = SOME 0w /\ ex (regs 9 + 104w + n2w i)) /\ helperImage021 image m ex /\ helperLayout021 ex (regs 8) (regs 9) (regs 2) /\
      runTable021 table m /\
      (!p:word64. w2n (p - 0x5940aw) < 17 ==>
          m p = SOME (EL (w2n (p - 0x5940aw)) ^text) /\ ex p) /\
      helperLayout021 (λp. ex p \/ w2n (p - 0x5d5a0w) < 596) (regs 8) (regs 9) (regs 2) /\
      runStackLayout021 ex (regs 9) (regs 8) (regs 2 - 16w) /\ regs 2 && 15w = 0w /\
      fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
     reloadFirst021 sub m ex /\ reloadSecond021 sub m ex /\ retagCode021 sub m ex /\
     transferInput021 sub m ex (regs 8) (regs 18) y /\ transferLayout021 sub (regs 8) (regs 9) /\
     stubInput021 m ex /\ EVERY (λd. stubLayout021 (regs 9 + d)) [0w;16w;24w;56w;64w] /\
     regs 18 && 3w = 0w /\ y && 3w = 0w /\ ~fit021 (value021 sub (regs 18) y)`
    by (
   map_every qexists_tac [
    `^memory (λi. EL (w2n i) selectorArities021) image table (λa:word64. if w2n a < 8 then SOME (w2w (ret >>> (8 * w2n a)):word8)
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
                   jumpBytes021 sub ++ (if sub then bytesSub021 else bytesAdd021)) a)`,
    `^executable`,
    `λi:num. if i = 2 then 4096w else if i = 12 then 2w else if i = 18 then 0x7ffffffffffffffcw else if i = 9 then 256w else 0w:word64`,
    `if sub then 0xfffffffffffffffcw else 4w:word64`] >>
   conj_tac >- (irule handlerInstalled) >>
   conj_tac >- (simp [] >> ACCEPT_TAC root_frame_layout) >>
   conj_tac >- EVAL_TAC >>
   conj_tac >- (gen_tac >> strip_tac >>
     `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7` by decide_tac >>
     gvs [] >> EVAL_TAC) >>
   conj_tac >- (irule helper >> simp []) >>
   conj_tac >- (simp [] >> ACCEPT_TAC bridge_layout) >>
   conj_tac >- (irule jumpData >> simp []) >>
   conj_tac >- (gen_tac >> mp_tac (Q.SPEC `p` textRange) >> simp [WORD_LO] >> rpt strip_tac >> gvs []) >>
   conj_tac >- (simp [] >> ACCEPT_TAC (SIMP_RULE (srw_ss()) [] live_helper_layout)) >>
   conj_tac >- (simp [] >> ACCEPT_TAC live_run_layout) >>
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
  simp [runLiveEntry021_def,bridgeEntry021_def,callEntry021_def,overflowEntry021_def,bareStateL3021_def,maskedL3021_def,PC_def,MCSR_def,
        NextFetch_def,GPR_def,gpr_def] >> rw [] >> simp []);
end;
