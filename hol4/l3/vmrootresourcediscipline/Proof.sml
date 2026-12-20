val _ = solve "vm_root_resource_fast_push_preserves_bounds"
  (rpt gen_tac >> strip_tac >> fs [vmRootResourceInvariant021_def] >> Omega.OMEGA_TAC);
val _ = solve "vm_root_resource_zero_fallback_preserves_bounds"
  (rpt gen_tac >> strip_tac >> fs [vmRootResourceInvariant021_def] >> EVAL_TAC);
val _ = solve "vm_root_resource_doubling_push_preserves_bounds"
  (rpt gen_tac >> strip_tac >>
   fs [vmRootResourceInvariant021_def, vmRootAllocationRequest021_def,
       vmRootAllocatorRequestBound021_def] >> Omega.OMEGA_TAC);
val _ = solve "vm_root_resource_allocator_limit_rejects_2_to_59"
  (EVAL_TAC);
val _ = solve "vm_root_resource_bounded_pop_preserves_bounds"
  (rpt gen_tac >> strip_tac >> fs [vmRootResourceInvariant021_def] >> Omega.OMEGA_TAC);
val _ = solve "vm_root_resource_bounded_multi_pop_preserves_bounds"
  (rpt gen_tac >> strip_tac >> fs [vmRootResourceInvariant021_def] >> decide_tac);
val _ = solve "vm_root_resource_callback_restore_preserves_bounds"
  (rpt gen_tac >> strip_tac >> fs [vmRootResourceInvariant021_def] >> decide_tac);
val _ = solve "vm_root_resource_doubling_boundary_and_next_request_wrap"
  (EVAL_TAC);
