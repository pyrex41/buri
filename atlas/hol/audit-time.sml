load "OriginTheory";
load "TimingReplayTheory";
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
 ("Retiming","tracks_bind tracks_delay tracks_trim timed_enter timed_fixed timed_invoke timed_select timed_call"),
 ("FlexRows","flex_step retimed_induction"),
 ("Dialog","finite_witness dialogue_sound retimed_clients"),
 ("DynDrive","drive_invoke dynamic_operator"),
 ("AutoEscape","same_allocation under_lambda auto_flex auto_drive"),
 ("DirectCert","scan_live link_live actual_output actual_link driver_certificate auto_generated auto_clients"),
 ("EscapeTests","driver_removes_site both_links ordinal_mismatch ordinal_refuted stable_link_certificate stable_link_clients delayed_generation delayed_clients depth_witness"),
 ("Origin","stamp_back stamp_text stamp_sites restore_total restore_sound origin_generation restore_survivor generated_ordinals changed_body_rejected successful_reentry"),
 ("TimingReplay","before_bytes retime_bytes renumber_bytes depth_bytes allocation_regression pin_certificate pin_clients")];
 print "TIMING AUDIT PASS\n" end;
