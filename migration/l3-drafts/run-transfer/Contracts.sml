(* run_primitive, 0x1daac through C.JR at 0x1dab6. The transfer
   stops before any fetch at the computed destination. *)
Definition runTransferBytes021_def:
 runTransferBytes021 : (word64 # word8) list =
   [(0x1daacw,0x10w);(0x1daadw,0x7dw);(0x1daaew,0x83w);(0x1daafw,0x3aw);
    (0x1dab0w,0x05w);(0x1dab1w,0x04w);(0x1dab2w,0xbaw);(0x1dab3w,0x96w);
    (0x1dab4w,0x29w);(0x1dab5w,0x4aw);(0x1dab6w,0x82w);(0x1dab7w,0x86w)]
End

Definition runTransferCode021_def:
 runTransferCode021 m ex <=>
    EVERY (λ(p,b). m p = SOME b /\ ex p) runTransferBytes021
End

Definition runTransferArgs021_def:
 runTransferArgs021 m (vm:word64) x y <=>
    vm && 7w = 0w /\
    readLE021 8 m (vm + 56w) = SOME x /\
    readLE021 8 m (vm + 64w) = SOME y
End

(* x13 retains the unmasked sum. JALR clears bit zero only in the PC. *)
Definition runTransferSum021_def:
 runTransferSum021 (raw:word32) : word64 = 0x5d5a0w + sw2sw raw
End

Definition runTarget021_def:
 runTarget021 raw = runTransferSum021 raw && 0xfffffffffffffffew
End

Definition runTransferRegs021_def:
 runTransferRegs021 regs raw x y =
    (20 =+ 10w) ((13 =+ runTransferSum021 raw)
       ((21 =+ y) ((12 =+ x) (runSelectorRegs021 regs raw))))
End

val goals = [
 ("run_transfer", “!m ex regs st raw x y.
    runTransferCode021 m ex /\ runTransferArgs021 m (regs 10) x y /\
    bareStateL3021 m (runSelectorRegs021 regs raw) 0x1daacw st ==>
    let post = FUNPOW Next 5 st in
    bareStateL3021 m (runTransferRegs021 regs raw x y) (runTarget021 raw) post /\
    PC post && 1w = 0w /\ hostFrameL3021 st post”),
 ("run_transfer_witness", “!i raw x y. w2n i < 149 ==>
    ?m ex regs st.
       regs 11 = i /\ regs 12 = 148w /\
       runSelectorCode021 m ex /\ runSlot021 m i raw /\
       runTransferCode021 m ex /\ runTransferArgs021 m (regs 10) x y /\
       bareStateL3021 m (runSelectorRegs021 regs raw) 0x1daacw st /\ ~st.done”)
];
