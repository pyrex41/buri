Definition publishSite021_def:
 publishSite021 sub off bytes m ex regs st <=>
   EVERY (λ(i,b). m (entry_pc021 sub + i) = SOME b /\ ex (entry_pc021 sub + i)) bytes /\
   bareStateL3021 m regs (entry_pc021 sub + off) st
End

val goals = [
 ("compute_top", “!sub m ex regs st.
   publishSite021 sub 218w [(218w,0x93w);(219w,6w);(220w,0x84w);(221w,2w)] m ex regs st ==>
   bareStateL3021 m ((13 =+ (regs 8 + 40w)) regs) (entry_pc021 sub + 222w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("read_first", “!sub m ex regs st x.
   publishSite021 sub 224w [(224w,0x83w);(225w,0x30w);(226w,4w);(227w,1w)] m ex regs st /\
   regs 8 && 7w = 0w /\ readLE021 8 m (regs 8 + 16w) = SOME x ==>
   bareStateL3021 m ((1 =+ x) regs) (entry_pc021 sub + 228w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("read_second", “!sub m ex regs st y.
   publishSite021 sub 232w [(232w,0x83w);(233w,0x30w);(234w,0x84w);(235w,1w)] m ex regs st /\
   regs 8 && 7w = 0w /\ readLE021 8 m (regs 8 + 24w) = SOME y ==>
   bareStateL3021 m ((1 =+ y) regs) (entry_pc021 sub + 236w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("selector", “!sub m ex regs st.
   publishSite021 sub 240w [(240w,if sub then 0x85w else 0x81w);(241w,0x45w)] m ex regs st ==>
   bareStateL3021 m ((11 =+ (if sub then 1w else 0w)) regs) (entry_pc021 sub + 242w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("link_pc", “!sub m ex regs st.
   publishSite021 sub 242w [(242w,0x17w);(243w,9w);(244w,0w);(245w,0w)] m ex regs st ==>
   bareStateL3021 m ((18 =+ (entry_pc021 sub + 242w)) regs) (entry_pc021 sub + 246w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("link_add", “!sub m ex regs st.
   publishSite021 sub 246w [(246w,0x13w);(247w,9w);(248w,0xc9w);(249w,0w)] m ex regs st ==>
   bareStateL3021 m ((18 =+ (regs 18 + 12w)) regs) (entry_pc021 sub + 250w) (Next st) /\
   hostFrameL3021 st (Next st)”),
 ("primitive_jump", “!sub m ex regs st.
   publishSite021 sub 250w [(250w,0x6fw);(251w,0x80w);(252w,if sub then 0xc2w else 0xd2w);
      (253w,if sub then 0x93w else 0x86w)] m ex regs st ==>
   bareStateL3021 m regs 0x66196w (Next st) /\ hostFrameL3021 st (Next st)”)
];
