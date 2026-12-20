Definition dispatchPrefix021_def:
 dispatchPrefix021 = runPrefix021 ++ MAP SND runSelectorBytes021 ++ MAP SND runTransferBytes021
End

Definition arithmeticDispatch021_def:
 arithmeticDispatch021 sub image table m ex regs y ret st <=>
   runLiveEntry021 sub image table m ex regs y ret st /\
   TAKE 56 image = dispatchPrefix021 /\ arithmeticPrefix021 table
End

val goals = [
 ("dispatch_slot", “!m ex regs st raw x y.
    runSelectorCode021 m ex /\ runTransferCode021 m ex /\
    bareStateL3021 m regs 0x1da94w st /\ regs 12 = 148w /\
    w2n (regs 11) < 149 /\ runSlot021 m (regs 11) raw /\
    runTransferArgs021 m (regs 10) x y ==>
    let post = FUNPOW Next 11 st in
    bareStateL3021 m (runTransferRegs021 regs raw x y) (runDestination021 raw) post /\
    PC post && 1w = 0w /\ hostFrameL3021 st post”),
 ("dispatch_table", “!table m ex regs st x y.
    runSelectorCode021 m ex /\ runTransferCode021 m ex /\
    bareStateL3021 m regs 0x1da94w st /\ regs 12 = 148w /\
    w2n (regs 11) < 149 /\ runTable021 table m /\
    runTransferArgs021 m (regs 10) x y ==>
    let raw = runOffset021 table (regs 11) in
    let post = FUNPOW Next 11 st in
    bareStateL3021 m (runTransferRegs021 regs raw x y) (runDestination021 raw) post /\
    hostFrameL3021 st post”),
 ("overflow_dispatch", “!sub image table m ex regs y ret st.
    arithmeticDispatch021 sub image table m ex regs y ret st ==>
    let post = FUNPOW Next 69 st in
    let mid = FUNPOW Next 58 st in
    PC post = 0x1dc34w /\ GPR 1w post = 0x1da72w /\ GPR 2w post = regs 2 - 192w /\
    GPR 8w post = regs 9 /\ GPR 9w post = regs 9 /\ GPR 10w post = regs 9 /\
    GPR 11w post = (if sub then 1w else 0w) /\ GPR 12w post = regs 18 /\
    GPR 13w post = 0x1dc34w /\ GPR 14w post = sw2sw (0xfffc0694w:word32) /\
    GPR 18w post = entry_pc021 sub + 254w /\ GPR 19w post = regs 19 /\
    GPR 20w post = 10w /\ GPR 21w post = y /\ hostFrameL3021 mid post /\
    (?m' r. bareStateL3021 m' r 0x1dc34w post /\ helperImage021 image m' ex /\
        runTable021 table m' /\ runOperands021 m' (regs 9) (regs 19) (regs 8) (regs 18) y /\
        epilogueFrame021 m' (regs 2 - 16w) (regs 8) 0x661a0w)”),
 ("dispatch_witness", “!sub image table ret.
    LENGTH image = 8190 /\ TAKE 56 image = dispatchPrefix021 /\
    LENGTH table = 596 /\ arithmeticPrefix021 table ==>
    ?m ex regs y st. arithmeticDispatch021 sub image table m ex regs y ret st /\
       regs 2 && 15w = 0w /\ ~st.done”)
];
