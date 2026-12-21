load "OriginWorldTheory";
load "DerivationsTheory";
load "WitnessChainTheory";
load "WitnessProfilesTheory";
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
 ("WorldBijection","join_bij preserves_alias equality_instruction install fresh_compatible reuse_compatible allocate_pair reentry cannot_merge origin_bijection closed_compatible"),
 ("OriginWorld","survivor_world survivor_values survivor_enter"),
 ("Producing","lam_proof invoke_proof drive_by_construction"),
 ("Issued","finish_exact certified_generation survivor_issued"),
 ("WorkProof","reachable_rows online_bundle"),
 ("Derivations","synthesize replay_valid exact_row proof_producing_graph syntax_valid source_certificate"),
 ("WitnessProfiles","profile_compat1_chain profile_compat2_chain profile_compat3_chain profile_hosts1_chain profile_hosts2_chain profile_hosts3_chain profile_five1_chain profile_five2_chain profile_five3_chain profile_five4_chain profile_five5_chain profile_seven1_chain profile_seven2_chain profile_seven3_chain profile_seven4_chain profile_seven5_chain profile_seven6_chain profile_seven7_chain"),
 ("WitnessChain","wgen_accepted wcomp_accepted w1_chain w2_chain w3_chain")];
 print "WITNESS AUDIT PASS\n" end;
