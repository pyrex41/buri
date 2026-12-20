(* Only the six bytes actually used by C.LD x10,16(x8) and LD x6,24(x8). *)
Definition reloadFirst021_def:
 reloadFirst021 sub (m:word64 -> word8 option) ex <=>
   EVERY (λ(off,b). m (entry_pc021 sub + off) = SOME b /\ ex (entry_pc021 sub + off))
     [(62w,8w);(63w,0x68w)]
End

Definition reloadSecond021_def:
 reloadSecond021 sub (m:word64 -> word8 option) ex <=>
   EVERY (λ(off,b). m (entry_pc021 sub + off) = SOME b /\ ex (entry_pc021 sub + off))
     [(64w,3w);(65w,0x33w);(66w,0x84w);(67w,1w)]
End

Definition reloadSlots021_def:
 reloadSlots021 m regs y <=>
   regs 8 && 7w = 0w /\
   readLE021 8 m (regs 8 + 24w) = SOME y /\
   readLE021 8 m (regs 8 + 16w) = SOME (regs 18)
End

val goals = [
 ("reload_x", “!sub m ex regs y st.
   reloadFirst021 sub m ex /\ reloadSlots021 m regs y /\
   bareStateL3021 m regs (entry_pc021 sub + 62w) st ==>
   bareStateL3021 m ((10 =+ regs 18) regs) (entry_pc021 sub + 64w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("reload_y", “!sub m ex regs y st.
   reloadSecond021 sub m ex /\ reloadSlots021 m regs y /\
   bareStateL3021 m regs (entry_pc021 sub + 64w) st ==>
   bareStateL3021 m ((6 =+ y) regs) (entry_pc021 sub + 68w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("reload_pair", “!sub m ex regs y st.
   reloadFirst021 sub m ex /\ reloadSecond021 sub m ex /\
   reloadSlots021 m regs y /\ bareStateL3021 m regs (entry_pc021 sub + 62w) st ==>
   bareStateL3021 m ((6 =+ y) ((10 =+ regs 18) regs)) (entry_pc021 sub + 68w)
     (Next (Next st)) /\ hostFrameL3021 st (Next (Next st))”),
 ("reload_path", “!sub m ex regs y ret st.
   fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
   bareStateL3021 m regs (entry_pc021 sub) st /\
   readLE021 8 m (regs 8 + 16w) = SOME (regs 18) /\
   reloadFirst021 sub m ex /\ reloadSecond021 sub m ex ==>
   let miss = (regs 18 && 3w <> 0w \/ y && 3w <> 0w) in
   let post = FUNPOW Next (if miss then 9 else 16) st in
   (miss \/ ~fit021 (value021 sub (regs 18) y)) ==>
   GPR 10w post = regs 18 /\ GPR 6w post = y /\
   PC post = entry_pc021 sub + 68w /\ hostFrameL3021 st post”),
 ("reload_witness", “!sub x y ret. ?m ex regs st.
   fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
   reloadFirst021 sub m ex /\ reloadSecond021 sub m ex /\
   reloadSlots021 m regs y /\ regs 18 = x /\
   bareStateL3021 m regs (entry_pc021 sub) st /\ ~st.done”)
];
