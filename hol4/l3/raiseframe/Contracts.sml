Definition raiseFrameBytes021_def:
 raiseFrameBytes021 : (word64 # word8) list =
  [(0x1c500w,0x79w);(0x1c501w,0x71w);(0x1c502w,0x06w);(0x1c503w,0xf4w);
   (0x1c504w,0x22w);(0x1c505w,0xf0w);(0x1c506w,0x26w);(0x1c507w,0xecw);
   (0x1c508w,0x4aw);(0x1c509w,0xe8w);(0x1c50aw,0x2aw);(0x1c50bw,0x84w);
   (0x1c50cw,0x28w);(0x1c50dw,0x75w);(0x1c50ew,0xb6w);(0x1c50fw,0x84w);
   (0x1c510w,0x2ew);(0x1c511w,0x89w);(0x1c512w,0x32w);(0x1c513w,0xe4w)]
End
Definition raiseFrameCode021_def:
 raiseFrameCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) raiseFrameBytes021
End
Definition raiseFrameBase021_def:
 raiseFrameBase021 (sp:word64) = sp - 48w
End
Definition raiseFrameMem021_def:
 raiseFrameMem021 put mem (r:num -> word64) =
  let s = r 2 in
  storeLE021 put
   (storeLE021 put
    (storeLE021 put
     (storeLE021 put
      (storeLE021 put mem (s - 8w) (r 1))
      (s - 16w) (r 8))
     (s - 24w) (r 9))
    (s - 32w) (r 18))
   (s - 40w) (r 12)
End
Definition raiseFrameLayout021_def:
 raiseFrameLayout021 ex (vm:word64) (sp:word64) <=>
   sp && 15w = 0w /\
   (vm + 104w) && 7w = 0w /\
   (!p:word64 . ex p ==> 40 <= w2n (p - (sp - 40w))) /\
   (!i:num . i < 8 ==> 40 <= w2n (vm + 104w + n2w i - (sp - 40w)))
End
Definition raiseFrameWriteAddr021_def:
 raiseFrameWriteAddr021 (sp:word64) (p:word64) <=>
   w2n (p - (sp - 40w)) < 40
End
val goals = [
 ("raise_frame", “!m ex r st count.
   raiseFrameCode021 m ex /\
   raiseFrameLayout021 ex (r 10) (r 2) /\
   readLE021 8 m (r 10 + 104w) = SOME count /\
   bareStateL3021 m r 0x1c500w st ==>
   let post = FUNPOW Next 10 st in
   let base = raiseFrameBase021 (r 2) in
   let rr = (10 =+ count) ((18 =+ r 11)
             ((9 =+ r 13) ((8 =+ r 10) ((2 =+ base) r)))) in
   bareStateL3021 (raiseFrameMem021 SOME m r) rr 0x1c514w post /\
   post.MEM8 = raiseFrameMem021 I st.MEM8 r /\
   (!p:word64 . ~raiseFrameWriteAddr021 (r 2) p ==>
        raiseFrameMem021 SOME m r p = m p) /\
   readLE021 8 (raiseFrameMem021 SOME m r) (base + 40w) = SOME (r 1) /\
   readLE021 8 (raiseFrameMem021 SOME m r) (base + 32w) = SOME (r 8) /\
   readLE021 8 (raiseFrameMem021 SOME m r) (base + 24w) = SOME (r 9) /\
   readLE021 8 (raiseFrameMem021 SOME m r) (base + 16w) = SOME (r 18) /\
   readLE021 8 (raiseFrameMem021 SOME m r) (base + 8w) = SOME (r 12) /\
   base && 15w = 0w /\
   post.procID = st.procID /\ post.done = st.done /\
   post.c_ExitCode = st.c_ExitCode” ),
 ("raise_frame_witness", “!count. ?m ex r st.
   raiseFrameCode021 m ex /\
   raiseFrameLayout021 ex (r 10) (r 2) /\
   readLE021 8 m (r 10 + 104w) = SOME count /\
   bareStateL3021 m r 0x1c500w st /\ ~st.done /\
   r 1 = 0x1f768w /\ r 2 = 2048w /\ r 10 = 256w /\
   r 11 = 0x5940aw /\ r 12 = 26w /\ r 13 = 1w” )
];
