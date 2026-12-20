(* These goals describe arithmetic implications. They assume that a request
   passed the named guard; they do not establish musl's source semantics,
   allocator success, or execution of the caller. *)
val goals = [
 ("vm_root_request_positive_capacity_exact", “!floor count cap:num.
   vmRootResourceInvariant021 floor count cap /\ 0 < cap ==>
   w2n (n2w (vmRootAllocationRequest021 cap):word64) =
     vmRootAllocationRequest021 cap”),
 ("vm_root_request_guard_and_capacity_bridge", “!floor count cap:num.
   vmRootResourceInvariant021 floor count cap /\ 0 < cap /\
   vmRootRequestGuardArithmetic021 (n2w (vmRootAllocationRequest021 cap)) ==>
   w2n (n2w (vmRootAllocationRequest021 cap):word64) = 16 * cap /\
   vmRootAllocatorRequestBound021 (vmRootAllocationRequest021 cap)”),
 ("vm_root_request_positive_full_push_preserves_invariant", “!floor count cap:num.
   vmRootResourceInvariant021 floor count cap /\ count = cap /\ cap <> 0 /\
   vmRootRequestGuardArithmetic021 (n2w (vmRootAllocationRequest021 cap)) ==>
   w2n (n2w (vmRootAllocationRequest021 cap):word64) = 16 * cap /\
   vmRootResourceInvariant021 floor (count + 1) (2 * cap)”),
 ("vm_root_request_guard_implies_allocator_arithmetic_bound", “!request:word64.
   vmRootRequestGuardArithmetic021 request ==>
   vmRootAllocatorRequestBound021 (w2n request)”),
 ("vm_root_request_restore_invariant", “!savedFloor savedCount savedCap currentCap:num.
   vmRootResourceInvariant021 savedFloor savedCount savedCap /\
   savedCap <= currentCap /\ currentCap < 2 ** 60 ==>
   vmRootResourceInvariant021 savedFloor savedCount currentCap”),
 ("vm_root_request_zero_fallback", “
   vmRootResourceInvariant021 0 0 0 /\
   vmRootRequestGuardArithmetic021 512w /\ w2n (512w:word64) = 512 /\
   vmRootResourceInvariant021 0 1 64”),
 ("vm_root_request_guard_alone_allows_wrap_witness", “?cap:num.
   cap = 2 ** 60 /\ vmRootAllocationRequest021 cap = 2 ** 64 /\
   w2n (n2w (vmRootAllocationRequest021 cap):word64) = 0 /\
   vmRootRequestGuardArithmetic021 (n2w (vmRootAllocationRequest021 cap)) /\
   ~vmRootResourceInvariant021 0 cap cap”)
];
