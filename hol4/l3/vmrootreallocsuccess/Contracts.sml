val goals = [
 ("vm_root_realloc_success_composed",
  “!m ex r st count.
    vmRootBranchA021 m ex /\ vmRootResumeCode021 m ex /\
    bareStateL3021 m r 0x110fcw st /\ r 10 <> 0w /\
    (r 8 + 0x140w) && 7w = 0w /\ (r 8 + 0x148w) && 7w = 0w /\
    (w2n (r 8 + 0x148w) + 8 <= 0x110fe \/ 0x1110e <= w2n (r 8 + 0x148w)) /\
    readLE021 8 m (r 8 + 0x140w) = SOME count ==>
    let post = FUNPOW Next 5 st in
    bareStateL3021 (storeLE021 SOME m (r 8 + 0x148w) (r 9))
      ((12 =+ (count + 1w)) ((13 =+ count) r)) 0x1110ew post /\
    vmRootResumeCode021 (storeLE021 SOME m (r 8 + 0x148w) (r 9)) ex /\
    (!p. post.MEM8 p = storeLE021 I st.MEM8 (r 8 + 0x148w) (r 9) p) /\
    vmRootResumeMeta021 st post” ),
 ("vm_root_realloc_success_joint_witness",
  “?m ex r st count.
    vmRootBranchA021 m ex /\ vmRootResumeCode021 m ex /\
    bareStateL3021 m r 0x110fcw st /\ ~st.done /\
    r 10 <> 0w /\ (r 10) && 7w = 0w /\
    (r 8 + 0x140w) && 7w = 0w /\ (r 8 + 0x148w) && 7w = 0w /\
    (w2n (r 8 + 0x148w) + 8 <= 0x110fe \/ 0x1110e <= w2n (r 8 + 0x148w)) /\
    readLE021 8 m (r 8 + 0x140w) = SOME count /\
    ((count = 1w /\ r 9 = 2w) \/ (count = 64w /\ r 9 = 128w))” )
];
