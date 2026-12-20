(* sj_primitive[6:36], file offset 0xda46. The stack saves precede this
   interval. Its successor at 0x1da64 performs the nargs_active store. *)
Definition selectorBytes021_def:
 selectorBytes021 : (word64 # word8) list =
   [(0x1da46w,0x13w);(0x1da47w,0x06w);(0x1da48w,0x40w);(0x1da49w,0x09w);
    (0x1da4aw,0x2aw);(0x1da4bw,0x84w);(0x1da4cw,0x63w);(0x1da4dw,0x6bw);
    (0x1da4ew,0xb6w);(0x1da4fw,0x00w);(0x1da50w,0x13w);(0x1da51w,0x95w);
    (0x1da52w,0x45w);(0x1da53w,0x00w);(0x1da54w,0x17w);(0x1da55w,0x36w);
    (0x1da56w,0x04w);(0x1da57w,0x00w);(0x1da58w,0x13w);(0x1da59w,0x06w);
    (0x1da5aw,0x46w);(0x1da5bw,0xb3w);(0x1da5cw,0x32w);(0x1da5dw,0x95w);
    (0x1da5ew,0x08w);(0x1da5fw,0x45w);(0x1da60w,0x11w);(0x1da61w,0xa0w);
    (0x1da62w,0x01w);(0x1da63w,0x45w)]
End

Definition selectorCode021_def:
 selectorCode021 m ex <=> EVERY (λ(p,b). m p = SOME b /\ ex p) selectorBytes021
End

(* Unsigned size_t index. The 16-byte record starts at 0x60588+16*i.
   C.LW at 0x1da5e sign-extends only the four bytes at record offset 8. *)
Definition selectorSlot021_def:
 selectorSlot021 m (i:word64) (raw:word32) <=>
   readLE021 4 m (0x60590w + (i << 4)) = SOME (w2w raw)
End

Definition selectorRegs021_def:
 selectorRegs021 (regs:num -> word64) (arity:word64) (tmp:word64) =
   (12 =+ tmp) ((10 =+ arity) ((8 =+ regs 10) regs))
End

(* Low four bytes at ELF file offsets 0x50590+16*i, for 0 <= i < 149.
   No constraints on name pointers or padding. *)
Definition selectorArities021_def:
 selectorArities021 : word32 list =
   [2w;2w;2w;2w;2w;2w;2w;2w;2w;1w;2w;1w;1w;1w;2w;2w;
    1w;1w;1w;1w;1w;1w;1w;1w;2w;3w;2w;1w;1w;1w;1w;1w;
    2w;1w;1w;2w;1w;1w;2w;1w;1w;1w;2w;1w;1w;2w;2w;3w;
    2w;1w;2w;1w;1w;1w;1w;3w;0w;0w;1w;0w;2w;1w;2w;2w;
    2w;2w;1w;1w;1w;2w;2w;2w;3w;3w;3w;2w;2w;2w;2w;3w;
    3w;3w;3w;1w;3w;5w;2w;2w;2w;1w;2w;2w;2w;1w;1w;1w;
    1w;2w;1w;1w;1w;3w;2w;2w;2w;2w;1w;1w;1w;3w;1w;3w;
    0w;0w;1w;2w;3w;2w;1w;0w;1w;0w;4w;1w;2w;1w;2w;3w;
    1w;1w;2w;2w;3w;1w;3w;5w;3w;1w;3w;3w;0w;2w;1w;0w;
    3w;0w;1w;0w;2w]
End

Definition selectorTable021_def:
 selectorTable021 m <=>
   (!i. i < 149 ==> selectorSlot021 m (n2w i) (EL i selectorArities021))
End

val goals = [
 ("selector_lookup", “!m ex regs st raw.
   selectorCode021 m ex /\ bareStateL3021 m regs 0x1da46w st /\
   w2n (regs 11) < 149 /\ selectorSlot021 m (regs 11) raw ==>
   let post = FUNPOW Next 9 st in
   bareStateL3021 m (selectorRegs021 regs (sw2sw raw) 0x60588w) 0x1da64w post /\
   hostFrameL3021 st post”),
 ("selector_oob", “!m ex regs st.
   selectorCode021 m ex /\ bareStateL3021 m regs 0x1da46w st /\
   149 <= w2n (regs 11) ==>
   let post = FUNPOW Next 4 st in
   bareStateL3021 m (selectorRegs021 regs 0w 148w) 0x1da64w post /\
   hostFrameL3021 st post”),
 ("selector_arithmetic", “!sub m ex regs st.
   selectorCode021 m ex /\ bareStateL3021 m regs 0x1da46w st /\
   regs 11 = (if sub then 1w else 0w) /\ selectorTable021 m ==>
   let post = FUNPOW Next 9 st in
   bareStateL3021 m (selectorRegs021 regs 2w 0x60588w) 0x1da64w post /\
   hostFrameL3021 st post”),
 ("selector_witness", “!regs raw. ?m ex st.
   selectorCode021 m ex /\ bareStateL3021 m regs 0x1da46w st /\
   (w2n (regs 11) < 149 ==> selectorSlot021 m (regs 11) raw) /\ ~st.done”),
 ("selector_table_witness", “!regs. ?m ex st.
   selectorCode021 m ex /\ selectorTable021 m /\
   bareStateL3021 m regs 0x1da46w st /\ ~st.done”)
];
