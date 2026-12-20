Definition retagCode021_def:
 retagCode021 sub (m:word64 -> word8 option) ex <=>
   EVERY (λ(off,b). m (entry_pc021 sub + off) = SOME b /\ ex (entry_pc021 sub + off))
     [(68w,0x33w);(69w,0x65w);(70w,0x65w);(71w,0w);
      (72w,0x93w);(73w,0x72w);(74w,0x35w);(75w,0w);
      (76w,0x63w);(77w,0x86w);(78w,2w);(79w,8w)]
End

val goals = [
 ("retag_or", “!sub m ex regs st.
   retagCode021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 68w) st ==>
   bareStateL3021 m ((10 =+ (regs 10 || regs 6)) regs) (entry_pc021 sub + 72w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("retag_mask", “!sub m ex regs st.
   retagCode021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 72w) st ==>
   bareStateL3021 m ((5 =+ (regs 10 && 3w)) regs) (entry_pc021 sub + 76w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("retag_branch", “!sub m ex regs st.
   retagCode021 sub m ex /\ bareStateL3021 m regs (entry_pc021 sub + 76w) st ==>
   bareStateL3021 m regs (entry_pc021 sub + (if regs 5 = 0w then 216w else 80w)) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("retag_path", “!sub m ex regs y ret st.
   fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
   bareStateL3021 m regs (entry_pc021 sub) st /\
   readLE021 8 m (regs 8 + 16w) = SOME (regs 18) /\
   reloadFirst021 sub m ex /\ reloadSecond021 sub m ex /\ retagCode021 sub m ex ==>
   let miss = (regs 18 && 3w <> 0w \/ y && 3w <> 0w) in
   let post = FUNPOW Next (if miss then 12 else 19) st in
   (miss \/ ~fit021 (value021 sub (regs 18) y)) ==>
   PC post = entry_pc021 sub + (if miss then 80w else 216w) /\
   GPR 10w post = (regs 18 || y) /\ GPR 6w post = y /\
   GPR 5w post = ((regs 18 || y) && 3w) /\ hostFrameL3021 st post”),
 ("retag_witness", “!sub x y ret. ?m ex regs st.
   fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
   reloadFirst021 sub m ex /\ reloadSecond021 sub m ex /\ retagCode021 sub m ex /\
   reloadSlots021 m regs y /\ regs 18 = x /\
   bareStateL3021 m regs (entry_pc021 sub) st /\ ~st.done”)
];
