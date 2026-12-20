(* These statements express arithmetic implications only. The allocator request
   bound and callback post-state conditions are premises; they establish neither
   allocator success nor callback behavior, and assert no runtime reachability. *)
val goals = [
 ("vm_root_resource_fast_push_preserves_bounds", “!floor count cap:num.
   vmRootResourceInvariant021 floor count cap /\ count < cap ==>
   vmRootResourceInvariant021 floor (count + 1) cap”),
 ("vm_root_resource_zero_fallback_preserves_bounds", “!floor count cap seed:num.
   vmRootResourceInvariant021 floor count cap /\
   floor = 0 /\ count = 0 /\ cap = 0 /\ seed = 64 ==>
   vmRootResourceInvariant021 floor (count + 1) seed”),
 ("vm_root_resource_doubling_push_preserves_bounds", “!floor count cap newCap request:num.
   vmRootResourceInvariant021 floor count cap /\ count = cap /\ cap <> 0 /\
   newCap = 2 * cap /\ request = vmRootAllocationRequest021 cap /\
   vmRootAllocatorRequestBound021 request ==>
   vmRootResourceInvariant021 floor (count + 1) newCap”),
 ("vm_root_resource_allocator_limit_rejects_2_to_59", “
   vmRootAllocationRequest021 (2 ** 59) = 2 ** 63 /\
   ~vmRootAllocatorRequestBound021 (vmRootAllocationRequest021 (2 ** 59))”),
 ("vm_root_resource_bounded_pop_preserves_bounds", “!floor count cap:num.
   vmRootResourceInvariant021 floor count cap /\ floor < count ==>
   vmRootResourceInvariant021 floor (count - 1) cap”),
 ("vm_root_resource_bounded_multi_pop_preserves_bounds", “!floor count cap n:num.
   vmRootResourceInvariant021 floor count cap /\ n <= count - floor ==>
   vmRootResourceInvariant021 floor (count - n) cap”),
 ("vm_root_resource_callback_restore_preserves_bounds", “!savedFloor savedCount savedCap currentFloor currentCount currentCap:num.
   vmRootResourceInvariant021 savedFloor savedCount savedCap /\
   vmRootResourceInvariant021 currentFloor currentCount currentCap /\
   savedCap <= currentCap /\ currentCap < 2 ** 60 /\
   currentFloor <= currentCount /\ currentCount <= currentCap ==>
   vmRootResourceInvariant021 savedFloor savedCount currentCap”),
 ("vm_root_resource_doubling_boundary_and_next_request_wrap", “
   vmRootResourceInvariant021 0 (2 ** 59) (2 ** 59) /\
   2 * (2 ** 59) = 2 ** 60 /\
   vmRootAllocationRequest021 (2 ** 60) = 2 ** 64 /\
   (n2w (vmRootAllocationRequest021 (2 ** 60)):word64) = 0w /\
   ~vmRootResourceInvariant021 0 (2 ** 60) (2 ** 60)”)
];
