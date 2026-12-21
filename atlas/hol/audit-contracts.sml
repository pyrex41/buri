load "ContractTheory";
load "ContractCallTheory";
load "ContractCaptureTheory";
load "ContractDriverTheory";
load "OnlineContractTheory";
load "IssuedContractTheory";
load "GenerateContractTheory";
load "ContractReplayTheory";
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
 ("Contract","matches_key ok_next ok_more ok_prim ok_build ok_litC projectionC evidence_sound checker_sound"),
 ("ContractCall","strengthenC liftC checked_vector callC call_clients"),
 ("ContractCapture","make_pairC make_selectC purityC coverageC keepC nonemptyC captureC"),
 ("ContractDriver","transportC lookup_start lookup_skip head_drive doubleC two_rowsC drive_captureC"),
 ("OnlineContract","sitesC drive_chain scan_chain source_sitesC onlineC"),
 ("IssuedContract","legal_chain seal_chain packet_cert pass_chain issuanceC"),
 ("GenerateContract","proof_exists retainedC general_call derivesC_rules derivesC_ind derivesC_cases"),
 ("ContractReplay","thorn_spine reads_chain saved_bundle nested_bundle readsC_rules readsC_ind readsC_cases")];
 print "CONTRACTS AUDIT PASS\n" end;
