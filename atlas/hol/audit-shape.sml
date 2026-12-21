load "ShapeGapTheory";
load "ShapeDriverTheory";
load "ShapeWireTheory";
load "ShapeReplayTheory";
load "LocalShapeTheory";
load "RowsShapeTheory";
load "GraphShapeTheory";
load "CompleteShapeTheory";
load "IssueShapeTheory";
load "BridgeShapeTheory";
val _=let
 fun inspect (name,labels) =
   let val _=if null(DB.axioms name) then () else raise Fail ("axioms in "^name)
       fun check s =
         let val th=GEN_ALL(DB.fetch name s)
         in if null(hyp th) andalso null(free_vars(concl th)) andalso
             (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))
            then print("PASS "^name^"."^s^"\n") else raise Fail ("unsafe "^s) end
   in app check (String.tokens Char.isSpace labels) end
in app inspect [

 ("ShapeGap","impure_tail impure_packet impure_args no_head body_gap force_nil no_graph"),
 ("ShapeDriver","shape_online"),
 ("ShapeWire","tablesS well_scoped refute6 wireS_rules wireS_ind wireS_cases tableS_rules tableS_ind tableS_cases"),
 ("ShapeReplay","thorn_intro reconstructS knownS calleeS actual_calleeS executionS"),
 ("LocalShape","run_done run_send run_bind run_jump select_firstS select_nextS"),
 ("RowsShape","scan_last scan_front nested_sites drivesS paramsS unfoldS selectS surfaceS_rules surfaceS_ind surfaceS_cases"),
 ("GraphShape","rootS getS idKey helperS readyS closedS frontierS totalS witnessesS"),
 ("CompleteShape","localS root_validS registersS actual_graphS"),
 ("IssueShape","cleanS capturesS helper_lookupS certifyS graph_edgesS close_graphS"),
 ("BridgeShape","uniqueS roundS decode_exactS issuanceS mutualS observersS")];
 print "SHAPE AUDIT PASS\n" end;
