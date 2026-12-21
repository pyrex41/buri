load "OnlineTheory";
load "RecursiveTheory";
val _ = let
 fun check t n =
  let val th=GEN_ALL(DB.fetch t n)
  in if null(hyp th) andalso null(free_vars(concl th)) andalso
      (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))
     then print ("SEALED "^t^"."^n^"\n")
     else raise Fail ("unsafe "^t^"."^n) end
 fun group(t,ns) =
   if null(DB.axioms t) then app (check t) ns else raise Fail ("axioms in "^t)
 in
 app group [("Agenda",["finite_agenda","termination","visit_closed"]),
  ("Raw",["empty_work","skip_work","expand_work","push_work","room_run",
    "seen_run","start_run","main_run","holes_run","actuals_run","frontier","visit_run",
    "online_termination","literal_terminates","scan_run","collect_run",
    "lookup_run","drive_lookup","driving_run","dynamic_enter","parameter_run","select_run","driver","recursive_fold","recursive_generation"]),
  ("Recursive",["generated_loop","loop_link","loop_timeout","recursive_equivalence","result","actual_recursive_specialization"]),
  ("Online",["graph_accepts","graph_correct","emission","total_stage","correct_stage","F3","F2"])];
 print "ONLINE AUDIT PASS\n"
 end;
