Definition exitBytes021_def:
 exitBytes021 : (word64 # word8) list =
   [(254w,8w);(255w,0xf0w);
    (256w,3w);(257w,0x39w);(258w,4w);(259w,2w);
    (260w,0x0dw);(261w,0xbfw);
    (54w,0x4aw);(55w,0x85w);
    (56w,3w);(57w,0x33w);(58w,4w);(59w,0w);
    (60w,2w);(61w,0x83w)]
End

Definition exitCode021_def:
 exitCode021 sub m ex <=>
   EVERY (λ(i,b). m (entry_pc021 sub + i) = SOME b /\ ex (entry_pc021 sub + i)) exitBytes021
End

Definition exitLayout021_def:
 exitLayout021 sub fp <=>
   fp && 7w = 0w /\
   EVERY (λ(i,b). 8 <= w2n (entry_pc021 sub + i - (fp + 32w))) exitBytes021
End

Definition exitRegs021_def:
 exitRegs021 (regs:num -> word64) ret =
   (6 =+ ret) ((10 =+ regs 10) ((18 =+ regs 10) regs))
End

val goals = [
 ("save_result", “!sub m ex regs st.
   exitCode021 sub m ex /\ exitLayout021 sub (regs 8) /\
   bareStateL3021 m regs (entry_pc021 sub + 254w) st ==>
   let m' = storeLE021 SOME m (regs 8 + 32w) (regs 10) in
   bareStateL3021 m' regs (entry_pc021 sub + 256w) (Next st) /\
   exitCode021 sub m' ex /\ readLE021 8 m' (regs 8 + 32w) = SOME (regs 10) /\
   readLE021 8 m' (regs 8) = readLE021 8 m (regs 8) /\
   (Next st).MEM8 = storeLE021 I st.MEM8 (regs 8 + 32w) (regs 10) /\
   (Next st).procID = st.procID /\ (Next st).done = st.done /\
   (Next st).c_ExitCode = st.c_ExitCode”),
 ("exit_steps", “!sub m ex regs ret st.
   exitCode021 sub m ex /\ regs 8 && 7w = 0w /\
   readLE021 8 m (regs 8 + 32w) = SOME (regs 10) /\ readLE021 8 m (regs 8) = SOME ret /\
   bareStateL3021 m regs (entry_pc021 sub + 256w) st ==>
   let post = FUNPOW Next 5 st in
   bareStateL3021 m (exitRegs021 regs ret) (ret && ~~~1w) post /\ hostFrameL3021 st post”),
 ("caller_return", “!sub m ex regs ret st.
   exitCode021 sub m ex /\ exitLayout021 sub (regs 8) /\
   readLE021 8 m (regs 8) = SOME ret /\ bareStateL3021 m regs (entry_pc021 sub + 254w) st ==>
   let post = FUNPOW Next 6 st in
   bareStateL3021 (storeLE021 SOME m (regs 8 + 32w) (regs 10))
     (exitRegs021 regs ret) (ret && ~~~1w) post /\
   GPR 10w post = regs 10 /\ GPR 18w post = regs 10 /\
   post.MEM8 = storeLE021 I st.MEM8 (regs 8 + 32w) (regs 10) /\
   post.procID = st.procID /\ post.done = st.done /\ post.c_ExitCode = st.c_ExitCode”),
 ("exit_witness", “!sub ret result. ?m ex regs st.
   exitCode021 sub m ex /\ exitLayout021 sub (regs 8) /\ readLE021 8 m (regs 8) = SOME ret /\
   bareStateL3021 m regs (entry_pc021 sub + 254w) st /\ regs 10 = result /\ ~st.done”)
];
