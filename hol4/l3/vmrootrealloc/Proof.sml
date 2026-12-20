val vm_root_scale = prove(
 “!m ex regs st. vmRootCode021 m ex /\ bareStateL3021 m regs 0x110f0w st ==>
   bareStateL3021 m ((11 =+ (regs 9 << 3)) regs) 0x110f4w (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootStep “0x110f0w:word64” “0x00349593w:word32”);
val vm_root_hi = prove(
 “!m ex regs st. vmRootCode021 m ex /\ bareStateL3021 m regs 0x110f4w st ==>
   bareStateL3021 m ((1 =+ 0x4e0f4w) regs) 0x110f8w (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootStep “0x110f4w:word64” “0x0003d097w:word32”);
val vm_root_realloc = prove(
 “!m ex regs st. vmRootCode021 m ex /\ regs 1 = 0x4e0f4w /\ bareStateL3021 m regs 0x110f8w st ==>
   bareStateL3021 m ((1 =+ 0x110fcw) regs) 0x4e1eew (Next st) /\ hostFrameL3021 st (Next st)”,
 vmRootStep “0x110f8w:word64” “0x0fa080e7w:word32”);
