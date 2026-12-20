(* The first two obligations take the memset postcondition as a premise.
   They do not claim that heap.c executed memset or that allocation succeeded. *)
val goals = [
 ("vm_root_init_zero_bytes_imply_three_fields", “!m vm.
   vmRootInitZeroBytes021 m vm ==>
   readLE021 8 m (vm + 312w) = SOME 0w /\
   readLE021 8 m (vm + 320w) = SOME 0w /\
   readLE021 8 m (vm + 328w) = SOME 0w”),
 ("vm_root_init_zero_prefix_implies_three_fields", “!m vm len:num.
   vmRootInitZeroPrefix021 m vm len ==>
   readLE021 8 m (vm + 312w) = SOME 0w /\
   readLE021 8 m (vm + 320w) = SOME 0w /\
   readLE021 8 m (vm + 328w) = SOME 0w”),
 ("vm_root_init_zero_bytes_satisfiable", “?m vm.
   vmRootInitZeroBytes021 m vm /\
   readLE021 8 m (vm + 312w) = SOME 0w /\
   readLE021 8 m (vm + 320w) = SOME 0w /\
   readLE021 8 m (vm + 328w) = SOME 0w”),
 ("vm_root_init_nonwrap_satisfiable", “?vm:word64. vmRootInitNoWrap021 vm”),
 ("vm_root_init_zero_prefix_satisfiable", “?m vm len:num.
   vmRootInitZeroPrefix021 m vm len /\ len = 336”),
 ("vm_root_init_offsets_nonwrapping", “!vm:word64.
   vmRootInitNoWrap021 vm ==>
   w2n (vm + 312w) = w2n vm + 312 /\
   w2n (vm + 320w) = w2n vm + 320 /\
   w2n (vm + 328w) = w2n vm + 328 /\
   w2n (vm + 335w) = w2n vm + 335”)
];
