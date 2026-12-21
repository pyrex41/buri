load "HeapReplayTheory";
val theories = ["Specialize","Machine","Heap","ClosureRows","Surface","HeapReplay"];
val _ = let val _ = app (fn name =>
  if null (DB.axioms name) then print ("NO LOCAL AXIOMS "^name^"\n")
  else raise Fail ("unexpected axioms in "^name)) theories;
val _ = app (fn th =>
  if null (hyp th) andalso null (free_vars (concl th)) then
     (print_thm th; print "\n")
  else raise Fail "open theorem")
  [ClosureRowsTheory.shape_derivation |> GEN_ALL, ClosureRowsTheory.symbolic_row |> GEN_ALL,
   HeapTheory.heap_specialization_sound, HeapTheory.heap_client_sound,
   HeapTheory.heap_three_projections, HeapReplayTheory.identity_clients,
   HeapReplayTheory.recursive_clients,HeapReplayTheory.closure_clients,
   HeapReplayTheory.lost_capture_impossible,HeapReplayTheory.wrong_body_impossible];
in print "HEAP AUDIT PASS\n" end;
