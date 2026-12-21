load "ExampleITheory";
load "SiteITheory";
load "DriveDTheory";
load "ClientsDTheory";load "WitnessDTheory";
load "WireReplayATheory";
load "RestoreRunTheory";
load "SolveATheory";
load "ArgumentsTheory";
load "OrderedTheory";
load "SubstitutionATheory";
load "ProverATheory";
load "SearchATheory";
load "ProofWireATheory";
load "ShenSearchTheory";
load "GenerateContractTheory";
load "ContractCycleTheory";
load "ContractWorldTheory";
open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Checked6Theory ContractTheory ContractCallTheory
 GenerateContractTheory ContractGraphTheory ContractWorldTheory ContractCycleTheory;
open ArgumentsTheory OrderedTheory SubstitutionATheory ProverATheory SearchATheory ProofWireATheory ShenSearchTheory;
open CaptureDTheory AllocateDTheory InvokeDTheory;
open SiteITheory;
val _=let
 fun ensure b s = if b then () else raise Fail s
 fun inspect thy name =
  let val th=DB.fetch thy name
  in ensure (null (DB.axioms thy) andalso null(hyp th) andalso
       (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))) name; th end
 fun check line = case String.fields (fn c=>c = #"|") line of
   [thy,name,s] =>
    let val expected=Parse.Term [QUOTE ("("^s^"):bool")]
    in if thy="-" then print ("SCHEMA "^name^"\n") else
       (ensure (aconv expected (concl(inspect thy name))) ("statement mismatch "^name);
        print ("PROVED "^name^"\n")) end
   | _ => raise Fail "target fields"
 val f=TextIO.openIn "targets-i.txt"
 val lines=String.tokens (fn c=> c = #"\n") (TextIO.inputAll f)
 val _=TextIO.closeIn f
 fun extra thy names = app (fn s=>(inspect thy s; print ("PASS "^s^"\n"))) (String.tokens Char.isSpace names)
in ensure (length lines=32) "target count";
 app check lines;
 extra "ContractGraph" "certB_rules certB_ind certB_cases guardedB clientsB graph_observers legacy_closed";
 extra "ContractWorld" "extended_clients";
 extra "ContractCycle" "send_proved headB row_stepB cycle_closed mutual_clients cycle_result two_effects";
 extra "SolveA" "cross_source proj_source fetch_source pick_source search_source solve_source executable_synthesis";
 extra "ProverA" "synth_complete inferredA silent_proof";
 extra "Ordered" "columns_plan";
 extra "ProofWireA" "proof_roundtrip key_roundtrip decode_canonical";
 extra "Arguments" "merge_selected merge_unique selected_arguments";
 extra "RestoreRun" "restore_execution spine_shape reconstruct_result";
 extra "WireReplayA" "emitted_terms reject_bad_tag";
 extra "CaptureD" "filter_related visibleD persistent_slot";
 extra "AllocateD" "stepD semantic_extension";
 extra "InvokeD" "applyD wrong_arityD";
 extra "RegistryD" "registeredD uniqueD shared_across_keys";
 extra "EscapesD" "startsD escapedD captured_valueD capture_and_apply";
 extra "ClientsD" "shared_applyD reindexedD client_replayD";
 extra "OriginD" "live_subset quoted_dataD surface_pathsD graph_pathsD chain_pathsD emitted_originD key_identityD chain_onlineD";
 extra "SourceD" "surface_scanD chain_scanD surface_sourceD checked_registryD";
 extra "DriveD" "route_originD routed_checkedD surface_routeD routed_onlineD";
 extra "WitnessD" "artifact_origins";
 extra "Invert" "bind_invert branch_eq materialI variableI projectI primitiveI actualsI foldI widenI decideI enterI abstractionI effectI callI primI siblingI chosenI undecidedI branchI headerI";
 extra "Lexical" "drivingI drive_sourceI";
 extra "GatherI" "certifyI selectI workI splitI finishI startI mainI";
 extra "SiteI" "registeredI originI graphI successful_onlineI general_sitesI";
 extra "ExampleI" "packet_wfI packet_onlineI";
 print "INVERSION PASS\n" end;
