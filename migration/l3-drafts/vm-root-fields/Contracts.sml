Definition vmRootFieldsBytes021_def:
 vmRootFieldsBytes021 : (word64 # word8) list =
   [(0x110ccw,0x83w);(0x110cdw,0x36w);(0x110cew,0x05w);(0x110cfw,0x14w);
    (0x110d0w,0x03w);(0x110d1w,0x37w);(0x110d2w,0x85w);(0x110d3w,0x14w);
    (0x110d4w,0x03w);(0x110d5w,0x35w);(0x110d6w,0x85w);(0x110d7w,0x13w)]
End
Definition vmRootFieldsCode021_def:
 vmRootFieldsCode021 m ex <=>
   EVERY (λ(p,b). m p = SOME b /\ ex p) vmRootFieldsBytes021
End
Definition vmRootFieldsLayout021_def:
 vmRootFieldsLayout021 vm <=>
   vm && 7w = 0w /\
   w2n vm + 0x140 + 8 < 2 ** 64 /\
   w2n vm + 0x148 + 8 < 2 ** 64 /\
   w2n vm + 0x138 + 8 < 2 ** 64 /\
   (w2n (vm + 0x140w) + 8 <= 0x110cc \/ 0x110d8 <= w2n (vm + 0x140w)) /\
   (w2n (vm + 0x148w) + 8 <= 0x110cc \/ 0x110d8 <= w2n (vm + 0x148w)) /\
   (w2n (vm + 0x138w) + 8 <= 0x110cc \/ 0x110d8 <= w2n (vm + 0x138w))
End
val goals = [
 ("vm_root_fields", “!m ex regs st vm root13 root14 root10.
    vmRootFieldsCode021 m ex /\ regs 10 = vm /\ vmRootFieldsLayout021 vm /\
    readLE021 8 m (vm + 0x140w) = SOME root13 /\
    readLE021 8 m (vm + 0x148w) = SOME root14 /\
    readLE021 8 m (vm + 0x138w) = SOME root10 /\
    bareStateL3021 m regs 0x110ccw st ==>
    let post = FUNPOW Next 3 st in
    bareStateL3021 m
      ((10 =+ root10) ((14 =+ root14) ((13 =+ root13) regs))) 0x110d8w post /\
    hostFrameL3021 st post /\ (!p. post.MEM8 p = st.MEM8 p)” ),
 ("vm_root_fields_witness", “!root13 root14 root10.
    ?regs vm m ex st. regs 10 = vm /\ vmRootFieldsLayout021 vm /\
      readLE021 8 m (vm + 0x140w) = SOME root13 /\
      readLE021 8 m (vm + 0x148w) = SOME root14 /\
      readLE021 8 m (vm + 0x138w) = SOME root10 /\
      vmRootFieldsCode021 m ex /\ bareStateL3021 m regs 0x110ccw st /\ ~st.done” )
];
