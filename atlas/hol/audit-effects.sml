load "Wire6Theory";
load "Gap5Theory";
load "InterDriverTheory";
load "Work5Theory";
load "Link6Theory";
load "Vector6Theory";
load "Pruning6Theory";
load "Call6Theory";
load "Checked6Theory";
load "Auto6Theory";
load "Inter6Theory";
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
 ("Wire6","wire6_rules wire6_cases wire6_ind table6_rules table6_cases table6_ind tables6 mapped6"),

 ("Gap5","perform_changes perform_impure args_impure named_impure inter_gap"),
 ("InterDriver","inter_online"),
 ("Work5","w_empty_work w_expand_work w_main_run w_scan_run w_unique_call split_bundle finish_bundle finish_exact run_start w_skip_work w_push_work w_room_run w_seen_run w_collect_run w_visit_run work_bundle reachable_rows online_bundle"),
 ("Link6","emitted6 member6 site_graph6 resolve6 linked6 frontier6 online_link6"),
 ("Vector6","ans_flip vec_eq follow_vec vec_bind vec_step vec_delay"),
 ("Pruning6","vkeep vomit vconst identity6 prepend6 prune_run6 plan6_rules plan6_ind plan6_cases"),
 ("Call6","prune_call6"),
 ("Checked6","cert6_step guarded6 clients6 cert6_rules cert6_ind cert6_cases"),
 ("Auto6","derive6 link6 selected6"),
 ("Inter6","scoped6 impossible5 inter_closed6 inter_replay separation6")];
 print "EFFECTS AUDIT PASS\n" end;
