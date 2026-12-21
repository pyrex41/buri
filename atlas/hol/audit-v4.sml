load "AdminTheory";
load "BackEdge4Theory";
load "GuardedTheory";
load "BodyTheory";
load "Slots4Theory";
load "Fundamental4Theory";
load "KeyBody4Theory";
load "Recur4Theory";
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
 ("Admin","right_delay marker_read marker_let follows_rescue tracks_rescue trap_eq timed_trap"),
 ("BackEdge4","delay_view unview4 drop_static timed_drop"),
 ("Guarded","cert4_step guarded4 clients4 cert4_rules cert4_ind cert4_cases"),
 ("Body","slot_fresh wrap_used no_new4 test_known nonempty4"),
 ("Slots4","cap_lookup cap_class capture_source capture_target wrap_certificate"),
 ("Fundamental4","program_lookup named4 pick_certificate local_extend generate_certificate zip_bound4 close_recursion fundamental4"),
 ("KeyBody4","dynamic_only unfold_literal slots_zip key_binding every_body"),
 ("Recur4","drop4 tables4 recur_closed recur_escape actual_escape")];
 print "V4 AUDIT PASS\n" end;
