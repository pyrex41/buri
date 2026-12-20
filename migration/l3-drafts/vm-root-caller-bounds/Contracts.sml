val goals = [
 ("vm_root_caller_full_implies_equality", “!count cap target:num.
   count <= cap /\ target = count + 1 /\ target < 2 ** 64 /\ cap < target ==>
   count = cap /\ target = cap + 1”),
 ("vm_root_caller_size_bound_gives_increment_no_wrap", “!count cap:num.
   count <= cap /\ 16 * cap < 2 ** 64 ==> count + 1 < 2 ** 64”),
 ("vm_root_caller_allocation_size_exact", “!cap:num.
   16 * cap < 2 ** 64 <=> cap < 2 ** 60”),
 ("vm_root_caller_allocation_size_boundary", “16 * (2 ** 60 - 1) < 2 ** 64 /\
   ~(16 * 2 ** 60 < 2 ** 64) /\
   16 * (2 ** 60) = 2 ** 64”),
 ("vm_root_caller_zero_fallback_loop", “!initialCap:word64. initialCap = 0w ==> vmRootStopAfter021 64w 1w 1 /\
   vmRootCapacityAt021 64w 0 = 64w /\
   vmRootCapacityAt021 64w 1 = 128w /\
   w2n (64w:word64) * 2 < 2 ** 64”),
 ("vm_root_caller_positive_full_loop", “!cap:word64.
   0 < w2n cap /\ w2n cap + 1 < 2 ** 64 /\ 4 * w2n cap < 2 ** 64 ==>
   vmRootStopAfter021 cap (n2w (w2n cap + 1)) 2 /\
   w2n (vmRootCapacityAt021 cap 1) = 2 * w2n cap /\
   w2n (vmRootCapacityAt021 cap 2) = 4 * w2n cap”),
 ("vm_root_caller_positive_full_loop_boundary", “!cap:word64.
   0 < w2n cap /\ 4 * w2n cap < 2 ** 64 /\
   w2n cap + 1 < 2 ** 64 ==>
   w2n (vmRootCapacityAt021 cap 2) = 4 * w2n cap”),
 ("vm_root_caller_size_and_loop_both_fail_boundary", “~(16 * (2 ** 62) < 2 ** 64) /\
   ~(4 * (2 ** 62) < 2 ** 64)”),
 ("vm_root_caller_size_safe_implies_loop_no_wrap", “!cap:num.
   16 * cap < 2 ** 64 ==> 4 * cap < 2 ** 64”),
 ("vm_root_caller_input_bound_nonvacuity", “?count cap:num.
   count = 0 /\ cap = 1 /\ count <= cap /\ count + 1 < 2 ** 64 /\ 16 * cap < 2 ** 64 /\ count < cap”)
];
