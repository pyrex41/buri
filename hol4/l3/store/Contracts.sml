(* Apply a byte embedding to the same little-endian update on either
   the partial installation map or the total L3 memory. *)
Definition storeLE021_def:
 storeLE021 (put:word8 -> 'a) (m:word64 -> 'a) a (v:word64) =
   (a =+ put ((7 >< 0) v))
   ((a + 1w =+ put ((15 >< 8) v))
   ((a + 2w =+ put ((23 >< 16) v))
   ((a + 3w =+ put ((31 >< 24) v))
   ((a + 4w =+ put ((39 >< 32) v))
   ((a + 5w =+ put ((47 >< 40) v))
   ((a + 6w =+ put ((55 >< 48) v))
   ((a + 7w =+ put ((63 >< 56) v)) m)))))))
End

Definition publicationStep021_def:
 publicationStep021 sub off bytes src disp next <=>
   !m ex regs st.
   EVERY (λ(i,b). m (entry_pc021 sub + i) = SOME b /\ ex (entry_pc021 sub + i)) bytes /\
   regs 9 && 7w = 0w /\ bareStateL3021 m regs (entry_pc021 sub + off) st ==>
   let a = regs 9 + disp in
   let v = regs src in
   let post = Next st in
   bareStateL3021 (storeLE021 SOME m a v) regs (entry_pc021 sub + next) post /\
   post.MEM8 = storeLE021 I st.MEM8 a v /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode /\
   post.c_ReserveLoad = st.c_ReserveLoad
End

val goals = [
 ("store_frame", “!sub. publicationStep021 sub 216w [(216w,0x80w);(217w,0xe8w)] 8 16w 218w”),
 ("store_top", “!sub. publicationStep021 sub 222w [(222w,0x94w);(223w,0xecw)] 13 24w 224w”),
 ("store_first", “!sub. publicationStep021 sub 228w
   [(228w,0x23w);(229w,0xbcw);(230w,0x14w);(231w,2w)] 1 56w 232w”),
 ("store_second", “!sub. publicationStep021 sub 236w
   [(236w,0x23w);(237w,0xb0w);(238w,0x14w);(239w,4w)] 1 64w 240w”)
];
