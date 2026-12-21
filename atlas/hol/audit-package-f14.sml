load "EscapeOTheory";load "LiveOTheory";
load "ProvenanceNTheory";load "InvariantNTheory";
load "AccumMTheory";load "DecodeMTheory";load "LiveMTheory";load "ValidMTheory";
load "BoundaryLTheory";
load "ChecksKTheory";
load "ClosureGTheory";
load "GraphHTheory";
load "WitnessJTheory";
load "LocalJTheory";
load "CaptureJTheory";
load "ContextHTheory";
load "WitnessFTheory";
load "ExampleETheory";load "DriveETheory";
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
open AgendaFTheory;
open LocalETheory ChoiceETheory CallETheory DriveETheory;
open ExecOTheory LinkOTheory TreeHTheory ContextualKTheory;
val _=let
 fun ensure b s = if b then () else raise Fail s
 fun inspect thy name =
  let val th=DB.fetch thy name
  in ensure (null (DB.axioms thy) andalso null(hyp th) andalso
       (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))) name; th end
 fun check line = case String.fields (fn c=>c = #"|") line of
   [thy,name,s] =>
    let val expected=Parse.Term [QUOTE ("("^s^"):bool")]
        val _=if name="worklist_produces_closed_graph" then ensure (null (free_vars expected)) "unbound #27" else ()
    in if thy="-" then print ("SCHEMA "^name^"\n") else
       (ensure (aconv expected (concl(inspect thy name))) ("statement mismatch "^name);
        print ("PROVED "^name^"\n")) end
   | _ => raise Fail "target fields"
 val f=TextIO.openIn "targets-o.txt"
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
 extra "LocalE" "compute_okE probe_pureE local_timeE local_certE";
 extra "ChoiceE" "primitive_certE branch_certE";
 extra "CallE" "packedE fold_certE inline_stepE";
 extra "ExampleE" "sample_legalE sample_soundE sample_eventsE no_event_omissionE missing_targetE wrong_targetE branch_eventE repeated_effectE";
 extra "HelpersE" "primitive_total enter_productive project_total shapes_total";
 extra "ColumnsE" "shape_staticE dispatch_safeE ordered_columnsE ordered_dispatchE";
 extra "RulesE" "deriveE_rules deriveE_ind replay_valid";
 extra "TotalE" "syntax_totalE";
 extra "ScopeE" "arityE table_injE scoped_syntaxE";
 extra "DriveE" "drive_exactE collect_exactE legal_inputE derived_sourceE row_witnessE generatedE";
 extra "AgendaF" "inputF selectF rowF chosenF edgeF localF reaches_domainF coverF exact_visitF bundleF execution_edgesF visit_entryF structural_graphF";
 extra "MixedF" "mixed_onlineF mixed_wfF mixed_tablesF mixed_gapF mixed_refutationF";
 extra "RepairF" "liftF mixed_callF certF_rules stepF guardedF clientsF";
 extra "WitnessF" "closed_mixedF planF repairedF recoveredF embedB_F closed_embeddingF";
 extra "GapG" "no_checkG folded_onlineG folded_wfG folded_tablesG gapG folded_refutationG";
 extra "SynthG" "infer_soundG liftG dispatchG";
 extra "RowsG" "zip_exactG signatureG universal_rowsG closure_iffG rootG graph_replayG generated_gapG";
 extra "EntryG" "fails_directG direct_issuance_refutedG entry_replayG recoveredG";
 extra "RetainedG" "certPlus_rules stepPlus guardedPlus clientsPlus embedF_Plus closed_embeddingPlus";
 extra "ClosureG" "keysG membersG entryG closed_generatedG unconditional_rowsG same_graphG";
 extra "ForwardH" "onlineH";
 extra "ScopeH" "wfH";
 extra "RejectH" "badH loseH gapH";
 extra "BlockH" "linkedH rowH blockedH";
 extra "VectorH" "args_certH args_planH dispatchH";
 extra "TreeH" "proofH_rules proofH_ind synthH";
 extra "InductH" "edge_columnsH doubleH inductH";
 extra "GraphH" "buildH closeH driverH unmetH";
 extra "ContextH" "env_soundH liftEnvH dispatchEnvH forwardedH lost_guardH";
 extra "ColumnsJ" "literalJ opaqueJ variableJ viewJ consJ recoverJ enterJ";
 extra "ContextualJ" "stepEnv guardedEnv clientsEnv embedPlus_Env closed_embeddingEnv";
 extra "CoverageJ" "oneJ coverageJ root_coverageJ full_driverJ";
 extra "FreshJ" "abstractionJ";
 extra "CaptureJ" "root_scopeJ sub_scopeJ lam_visibleJ slot_visibleJ lam_scopeJ slot_scopeJ emit_uniqueJ scoped_variableJ fresh_bodyJ shared_bodyJ";
 extra "DriverJ" "args_certJ args_planJ dispatchJ synthJ doubleJ inductJ buildJ closeJ driverJ";
 extra "LocalJ" "bindingJ variable_resultJ edge_readyJ generated_callJ";
 extra "TablesJ" "injectJ formalsJ prunedJ sourceJ ranksJ entries_eqJ uniqueJ targetJ";
 extra "WitnessJ" "keysJ nestedJ membersJ relayJ entryJ closedJ recoveredJ replayJ";
 extra "BoundsK" "component_soundK project_boundK bound_soundK ansBoundK liftBoundK dispatchBoundK";
 extra "ChecksK" "defsK pickerK historiesK mainRowK relayRowK allRowsK issuedClosureK";
 extra "ColumnsK" "literalK opaqueK variableK viewK consK recoverK enterK projected_viewK";
 extra "ContextualK" "stepBound guardedBound clientsBound embedEnv_Bound closed_embeddingBound";
 extra "DriverK" "abstractionK args_certK args_planK dispatchK synthK doubleK inductK buildK closeK driverK";
 extra "LowerK" "cons_colsK columnsK leafK op_scopeK op_shapeK";
 extra "ProjectK" "onlineK";
 extra "RecoverK" "keysK membersK checkRelayK entryK closedK recoveredK replayK";
 extra "RefuteK" "relay_memberK blockedK impossibleK linkedK no_dischargeK";
 extra "RejectK" "badK loseK gapK";
 extra "ScopeK" "wfK";
 extra "SimultaneousK" "liveK emptyK spine_shapesK route_readyK simultaneousK dischargeK graphK";
 extra "BoundaryL" "memberL wrongL noAlignmentL fromBodyL correctedL policyGapL policyFreshL";
 extra "LinksL" "completeL retainedL edgeL routingL splitL effectL vectorL keptL lookupL branchL enterL litReachL generationL exactL reduceL oneRowL remainingL alignmentL closedL";
 extra "PolicyL" "onlineL wfL";
 extra "AccumM" "accumulatorM emissionM sourceCorrespondenceM emittedAllocationM";
 extra "DecodeM" "primReadM correspondenceM frontendM";
 extra "LiveM" "nameStepM source0M source1M source2M source3M source4M lower0M lower1M lower2M lower3M";
 extra "NamesM" "availableM firstM stepM markerM_fresh siteM_fresh lexicalM captureM captureWitnessM shadowM nearestM sourceAllocationM";
 extra "SlotsM" "scopedBodyM noMarkerM filterM slotUsedM lowerUsedM freshAlignmentM closedUsedM sharedAlignmentM slotLookupM";
 extra "ValidM" "validScopeM acceptedAllocationM";
 extra "WalkM" "padCheckedM padFreeM scanM bodyM closureFreeM lambdaM operatorM callWalkM classifyM defsCheckedM checkedProgramM appendM reserveM walkRangeM defsRangeM allocationM";
 extra "WireM" "readM";
 extra "InvariantN" "initialN preserveN walkN traverseN extractN frontierN closeN blockedN rejectPolicyN pruneUsesN noNewUsesN sharedBodyN sharedFromScanN impossibleImageN refuteRaw27N plusN varsN counterN thenN generatedShapeN drivenCounterN alignedCounterN";
 extra "ProvenanceN" "materialIPairN variableIPairN unaryIPairN arithmeticIPairN binaryIPairN projectIPairN primitiveIPairN actualsIPairN foldIPairN widenIPairN decideIPairN enterIPairN abstractionIPairN effectIPairN callIPairN simpleTopIPairN primIPairN siblingIPairN chosenIPairN undecidedIPairN branchIPairN drivingIPairN drive_sourceIPairN certifyIPairN selectIPairN workIPairN splitIPairN finishIPairN startIPairN mainIPairN successful_onlineIPairN eraseHeadN eraseN originPolicyN";
 extra "PublicO" "nilO consO legalArgsO lenO opO callO padO lamO containsO lambdaWalkO opSafeO walkO defsSigO programSigO rowO defsO wfO classifiedO";
 extra "ExecO" "arityEqO checkCompleteO checkSoundO validationO correspondenceO frontendWFO noBadO distinctO publicWFO publicRunsO";
 extra "LiveO" "siteStepO public0O public1O public2O public3O public4O public5O public6O public7O public8O public9O public10O public11O public12O public13O";
 extra "LinkO" "paramsRowsO paramsRowO makerLinkO makerSourceO makerO publicIssueO publicCloseO";
 extra "RowsO" "decodeO sourceWireO pruneWireO issuedWireO readyO plainRowO coveredRowO remainingO plainGraphO";
 extra "EscapeO" "keptBindingO keptVarO liveVarsO liftO underO baseO invertO chainLowerO alignChainO outstandingO chainGraphO chainRunO escapeRunO";
 print "PACKAGE F14 PASS\n" end;
