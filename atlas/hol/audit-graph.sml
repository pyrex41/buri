load "GraphBoundaryTheory";
load "Issue5Theory";
load "Pure5Theory";
load "Checked5Theory";
load "Selection5Theory";
load "Dispatch5Theory";
load "Examples5Theory";
load "Sites5Theory";
load "Grow5Theory";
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
 ("GraphBoundary","actual_fold impossible4 counterexample actual_tail"),
 ("Issue5","issue_same issue_tail issue_free issue_split issue_recur issue_grow issue_dead issue_pool issue_twins issue_collide"),
 ("Pure5","pure_run pure_timed pad_follows pad_tracks call_pad specialized_call pure_select pure5_rules pure5_ind pure5_cases"),
 ("Checked5","cert5_step guarded5 clients5 cert4_included closed4_included cert5_rules cert5_ind cert5_cases"),
 ("Selection5","v5_holes_run v5_actuals_run v5_frontier prune_holes5 choose5"),
 ("Dispatch5","unpack5 spine_ready drop_columns same_width link_selected actual_dispatch"),
 ("Examples5","false_graph repaired trailing tail_replay suffix_gap driver_graph_separation trailing_graph_separation"),
 ("Sites5","wrap5 site_lookup site_unique origin_step"),
 ("Grow5","entry5 back5 fold_two growing_graph growing_replay")];
 print "GRAPH AUDIT PASS\n" end;
