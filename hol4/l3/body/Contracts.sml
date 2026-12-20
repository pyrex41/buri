(* Each successful partial-model step from a captured site must simulate
   one actual L3 Next transition. Missing bytes and rejected accesses
   do not denote L3 faults. *)
Definition simSiteL3021_def:
 simSiteL3021 sub (off:word64) <=>
    !m ex regs st pc' regs'.
      fullBlock021 sub m ex /\
      bareStateL3021 m regs (entry_pc021 sub + off) st /\
      byteRun021 1 m ex (entry_pc021 sub + off) regs = SOME (pc',regs') ==>
      bareStateL3021 m regs' pc' (Next st) /\ hostFrameL3021 st (Next st)
End

val goals = [
 ("move_in", “!sub. simSiteL3021 sub 10w”),
 ("operand", “!sub. simSiteL3021 sub 12w”),
 ("tags", “!sub. simSiteL3021 sub 14w”),
 ("mask", “!sub. simSiteL3021 sub 18w”),
 ("tag_guard", “!sub. simSiteL3021 sub 22w”),
 ("xor_args", “!sub. simSiteL3021 sub 26w”),
 ("add_or_borrow", “!sub. simSiteL3021 sub 30w”),
 ("carry_or_sub", “!sub. simSiteL3021 sub (if sub then 34w else 32w)”),
 ("xor_result", “!sub. simSiteL3021 sub 36w”),
 ("shift", “!sub. simSiteL3021 sub 40w”),
 ("overflow", “!sub. simSiteL3021 sub 44w”),
 ("fit_guard", “!sub. simSiteL3021 sub 48w”),
 ("save", “!sub. simSiteL3021 sub 52w”),
 ("move_out", “!sub. simSiteL3021 sub 54w”),
 ("return_address", “!sub. simSiteL3021 sub 56w”),
 ("return", “!sub. simSiteL3021 sub 60w”)
];
