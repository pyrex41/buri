Definition transferBytes021_def:
 transferBytes021 sub : (word64 # word8) list =
   [(216w,0x80w);(217w,0xe8w);
    (218w,0x93w);(219w,6w);(220w,0x84w);(221w,2w);
    (222w,0x94w);(223w,0xecw);
    (224w,0x83w);(225w,0x30w);(226w,4w);(227w,1w);
    (228w,0x23w);(229w,0xbcw);(230w,0x14w);(231w,2w);
    (232w,0x83w);(233w,0x30w);(234w,0x84w);(235w,1w);
    (236w,0x23w);(237w,0xb0w);(238w,0x14w);(239w,4w);
    (240w,if sub then 0x85w else 0x81w);(241w,0x45w);
    (242w,0x17w);(243w,9w);(244w,0w);(245w,0w);
    (246w,0x13w);(247w,9w);(248w,0xc9w);(249w,0w);
    (250w,0x6fw);(251w,0x80w);(252w,if sub then 0xc2w else 0xd2w);
    (253w,if sub then 0x93w else 0x86w)]
End

Definition transferInput021_def:
 transferInput021 sub m ex fp x y <=>
   EVERY (λ(i,b). m (entry_pc021 sub + i) = SOME b /\ ex (entry_pc021 sub + i))
     (transferBytes021 sub) /\
   readLE021 8 m (fp + 16w) = SOME x /\ readLE021 8 m (fp + 24w) = SOME y
End

Definition outsideStore021_def:
 outsideStore021 (a:word64) p <=> 8 <= w2n (p - a)
End

Definition isolatedStore021_def:
 isolatedStore021 sub fp a <=>
   EVERY (λ(i,b). outsideStore021 a (entry_pc021 sub + i)) (transferBytes021 sub) /\
   EVERY (λi. outsideStore021 a (fp + i))
     [16w;17w;18w;19w;20w;21w;22w;23w;24w;25w;26w;27w;28w;29w;30w;31w]
End

Definition transferLayout021_def:
 transferLayout021 sub fp vm <=>
   fp && 7w = 0w /\ vm && 7w = 0w /\
   EVERY (λd. isolatedStore021 sub fp (vm + d)) [16w;24w;56w;64w]
End

Definition transferMem021_def:
 transferMem021 put m fp vm x y =
   storeLE021 put (storeLE021 put (storeLE021 put (storeLE021 put m
     (vm + 16w) fp) (vm + 24w) (fp + 40w)) (vm + 56w) x) (vm + 64w) y
End

Definition transferRegs021_def:
 transferRegs021 sub regs y =
   (18 =+ (entry_pc021 sub + 254w)) ((11 =+ (if sub then 1w else 0w))
    ((1 =+ y) ((13 =+ (regs 8 + 40w)) regs)))
End

val goals = [
 ("preserve_inputs", “!sub m ex fp x y a v.
   transferInput021 sub m ex fp x y /\ isolatedStore021 sub fp a ==>
   transferInput021 sub (storeLE021 SOME m a v) ex fp x y”),
 ("primitive_transfer", “!sub m ex regs x y st.
   transferInput021 sub m ex (regs 8) x y /\ transferLayout021 sub (regs 8) (regs 9) /\
   bareStateL3021 m regs (entry_pc021 sub + 216w) st ==>
   let post = FUNPOW Next 11 st in
   let m' = transferMem021 SOME m (regs 8) (regs 9) x y in
   bareStateL3021 m' (transferRegs021 sub regs y) 0x66196w post /\
   transferInput021 sub m' ex (regs 8) x y /\
   post.MEM8 = transferMem021 I st.MEM8 (regs 8) (regs 9) x y /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("transfer_witness", “!sub x y. ?m ex regs st.
   transferInput021 sub m ex (regs 8) x y /\ transferLayout021 sub (regs 8) (regs 9) /\
   bareStateL3021 m regs (entry_pc021 sub + 216w) st /\ ~st.done”)
];
