val request_exact = solve "vm_root_request_positive_capacity_exact"
 (rpt gen_tac >> strip_tac >>
  fs [vmRootResourceInvariant021_def,vmRootAllocationRequest021_def] >>
  `16 * cap < 2 ** 64` by Omega.OMEGA_TAC >>
  simp [w2n_n2w,dimword_64,LESS_MOD]);
(* The file is bounded, inert data. Only this literal CoST step is admitted. *)
val request_plan_ok = (let
  val input = TextIO.openIn "candidate.plan"
  val bytes = TextIO.inputN (input,64)
  val extra = TextIO.input1 input
  val _ = TextIO.closeIn input
in
  String.size bytes <= 64 andalso extra = NONE andalso bytes = "TRANS a b c\n"
end) handle _ => false;
val _ = if request_plan_ok then () else raise Fail "COST_BAD_REQUEST_PLAN";
val request_exact_expanded = prove
 ( “!floor count cap:num. vmRootResourceInvariant021 floor count cap /\
   0 < cap ==> w2n (n2w (vmRootAllocationRequest021 cap):word64) = 16 * cap”,
  rpt gen_tac >> strip_tac >>
  `w2n (n2w (vmRootAllocationRequest021 cap):word64) = vmRootAllocationRequest021 cap` by
    metis_tac [request_exact] >>
  `vmRootAllocationRequest021 cap = 16 * cap` by
    simp [vmRootAllocationRequest021_def] >>
  `w2n (n2w (vmRootAllocationRequest021 cap):word64) = 16 * cap` by
    (if request_plan_ok then
       ACCEPT_TAC (TRANS
        (ASSUME “w2n (n2w (vmRootAllocationRequest021 cap):word64) = vmRootAllocationRequest021 cap”)
        (ASSUME “vmRootAllocationRequest021 cap = 16 * cap”))
     else failwith "COST_BAD_REQUEST_PLAN") >>
  fs []);

val _ = solve "vm_root_request_guard_and_capacity_bridge"
 (rpt gen_tac >> strip_tac >>
  fs [vmRootAllocationRequest021_def] >>
  `0 < cap` by decide_tac >>
  `w2n (n2w (16 * cap):word64) = 16 * cap` by
    metis_tac [request_exact_expanded,vmRootAllocationRequest021_def] >>
  fs [vmRootResourceInvariant021_def,
      vmRootRequestGuardArithmetic021_def,vmRootAllocatorRequestBound021_def] >>
  TRY Omega.OMEGA_TAC);

val _ = solve "vm_root_request_positive_full_push_preserves_invariant"
 (rpt gen_tac >> strip_tac >>
  fs [vmRootAllocationRequest021_def] >>
  `0 < cap` by decide_tac >>
  `w2n (n2w (16 * cap):word64) = 16 * cap` by
    metis_tac [request_exact_expanded,vmRootAllocationRequest021_def] >>
  fs [vmRootResourceInvariant021_def,vmRootRequestGuardArithmetic021_def] >>
  `16 * cap < 2 ** 63 - 4097` by metis_tac [] >>
  `2 * cap < 2 ** 60` by (EVAL_TAC >> Omega.OMEGA_TAC) >>
  `cap + 1 <= 2 * cap` by decide_tac >>
  simp [] >> Omega.OMEGA_TAC);

val _ = solve "vm_root_request_guard_implies_allocator_arithmetic_bound"
 (rpt gen_tac >> strip_tac >>
  fs [vmRootRequestGuardArithmetic021_def,vmRootAllocatorRequestBound021_def] >>
  Omega.OMEGA_TAC);

val _ = solve "vm_root_request_restore_invariant"
 (rpt gen_tac >> strip_tac >>
  fs [vmRootResourceInvariant021_def] >> decide_tac);

val _ = solve "vm_root_request_zero_fallback"
 (EVAL_TAC);

val _ = solve "vm_root_request_guard_alone_allows_wrap_witness"
 (qexists_tac `2 ** 60` >> EVAL_TAC);
