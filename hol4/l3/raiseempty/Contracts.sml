Definition raiseAllBytes021_def:
 raiseAllBytes021 = raiseFrameBytes021 ++ raiseQuietBytes021 ++ raiseRootBytes021
End

Definition raiseAllExec021_def:
 raiseAllExec021 ex <=> EVERY (λ(p,b). ex p) raiseAllBytes021
End

Definition raiseEmptyPostRegs021_def:
 raiseEmptyPostRegs021 (r:num -> word64) =
   (11 =+ (raiseFrameBase021 (r 2) + 8w))
    ((10 =+ r 10) ((1 =+ 0x1c534w)
     ((18 =+ r 11) ((9 =+ r 13) ((8 =+ r 10)
      ((2 =+ raiseFrameBase021 (r 2)) r))))))
End

val goals = [
 ("raise_empty_call", “!m ex r st.
    raiseFrameCode021 m ex /\ raiseQuietCode021 m ex /\ raiseRootCode021 m ex /\
    raiseFrameLayout021 ex (r 10) (r 2) /\
    readLE021 8 m (r 10 + 104w) = SOME 0w /\
    bareStateL3021 m r 0x1c500w st ==>
    let post = FUNPOW Next 15 st in
    let base = raiseFrameBase021 (r 2) in
    bareStateL3021 (raiseFrameMem021 SOME m r) (raiseEmptyPostRegs021 r) 0x110c0w post /\
    hostFrameL3021 (FUNPOW Next 10 st) post /\
    post.procID = st.procID /\ post.done = st.done /\
    post.c_ExitCode = st.c_ExitCode /\
    (MCSR post).mtohost = (MCSR st).mtohost /\
    (!p. post.MEM8 p = (raiseFrameMem021 I st.MEM8 r) p) /\
    (!p:word64. ~raiseFrameWriteAddr021 (r 2) p ==>
       raiseFrameMem021 SOME m r p = m p) /\
    raiseQuietCode021 (raiseFrameMem021 SOME m r) ex /\
    raiseRootCode021 (raiseFrameMem021 SOME m r) ex /\
    readLE021 8 (raiseFrameMem021 SOME m r) (base + 8w) = SOME (r 12) /\
    base && 15w = 0w /\
    post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("raise_empty_call_witness", “?m ex r st.
    raiseAllExec021 ex /\
    raiseFrameCode021 m ex /\ raiseQuietCode021 m ex /\ raiseRootCode021 m ex /\
    raiseFrameLayout021 ex (r 10) (r 2) /\
    readLE021 8 m (r 10 + 104w) = SOME 0w /\
    bareStateL3021 m r 0x1c500w st /\ ~st.done /\
    r 1 = 0x1f768w /\ r 2 = 2048w /\ r 8 = 256w /\
    r 10 = 256w /\ r 11 = 0x5940aw /\ r 12 = 0x1234w /\ r 13 = 1w”)
];
