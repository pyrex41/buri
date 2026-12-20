Definition arithmeticStepsL3021_def:
 arithmeticStepsL3021 sub x y =
   if x && 3w <> 0w \/ y && 3w <> 0w then 7
   else if fit021 (value021 sub x y) then 18 else 14
End

Definition bodyPC021_def:
 bodyPC021 sub pc <=>
   EXISTS (λoff. pc = entry_pc021 sub + off)
     [10w;12w;14w;18w;22w;26w;30w;if sub then 34w else 32w;
      36w;40w;44w;48w;52w;54w;56w;60w]
End

Definition covered021_def:
 (covered021 0 sub m ex pc regs <=> T) /\
 (covered021 (SUC n) sub m ex pc regs <=>
   bodyPC021 sub pc /\
   case byteRun021 1 m ex pc regs of NONE => F
   | SOME (dest,post) => covered021 n sub m ex dest post)
End

val goals = [
 ("body_covered", “!sub m ex regs y ret.
   fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret ==>
   covered021 (arithmeticStepsL3021 sub (regs 18) y - 2)
      sub m ex (entry_pc021 sub + 10w) (countRegsL3021 regs)”),
 ("arithmetic_path", “!sub m ex regs y ret st.
   fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
   bareStateL3021 m regs (entry_pc021 sub) st ==>
   let n = arithmeticStepsL3021 sub (regs 18) y in
   ?pc post. byteRun021 n m ex (entry_pc021 sub) regs = SOME (pc,post) /\
      bareStateL3021 m post pc (FUNPOW Next n st) /\ hostFrameL3021 st (FUNPOW Next n st) /\
      byteFunction021 sub m ex regs y ret”),
 ("path_witness", “!sub x y ret. ?m ex regs st.
    fullBlock021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\ regs 18 = x /\
    bareStateL3021 m regs (entry_pc021 sub) st /\ ~st.done”)
];
