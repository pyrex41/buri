open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory
     buriKLParseTheory buriKLPrimitivesTheory buriKLControlTheory;
val _ = new_theory "buriKLWellFormed";

Definition frame_ok_def:
 frame_ok n f = case f of
   KLet _ _ rho => eok n rho | KIf _ _ rho => eok n rho
 | KAnd _ rho => eok n rho | KOr _ rho => eok n rho
 | KCond _ _ rho => eok n rho | KTrap _ rho => eok n rho
 | KHead _ rho => eok n rho | KAndR => T | KOrR => T
 | KArgs fv done _ rho => vok n fv /\ lok n done /\ eok n rho
 | KCallArgs _ done _ rho => lok n done /\ eok n rho
 | KApply args => lok n args
End
Definition control_ok_def:
 control_ok n c = case c of Eval rho _ => eok n rho | Ret v => vok n v | _ => T
End
Definition wf_def:
 wf c <=> control_ok (LENGTH c.mem.heap) c.ctl /\
          EVERY (frame_ok (LENGTH c.mem.heap)) c.kont /\ store_ok c.mem
End
Definition move_ok_def:
 move_ok m = case m of MTau c => wf c | MIO _ kk => (!r. wf (kk r)) | _ => T
End
Definition profile_ok_def:
 profile_ok P = vok 0 P.absvector_fill
End
Definition pout_ok_def:
 pout_ok s out = case out of
   ORet v s' => store_ok s' /\ vok (LENGTH s'.heap) v /\ LENGTH s.heap <= LENGTH s'.heap
 | _ => T
End
Definition presult_ok_def:
 presult_ok s r = case r of PDone out => pout_ok s out
 | PIO _ kk => (!resp. pout_ok s (kk resp))
End
(* Rocq combine stops at the shorter list, including unequal input lengths. *)
Definition combine_def:
 (combine [] ys = []) /\
 (combine (x::xs) [] = []) /\
 (combine (x::xs) (y::ys) = (x,y)::combine xs ys)
End

val goals = [
 ("frame_mono", ``!n m f. n <= m ==> frame_ok n f ==> frame_ok m f``),
 ("frames_mono", ``!n m k. n <= m ==> EVERY (frame_ok n) k ==> EVERY (frame_ok m) k``),
 ("control_mono", ``!n m c. n <= m ==> control_ok n c ==> control_ok m c``),
 ("lok_app", ``!n a b. lok n a ==> lok n b ==> lok n (a ++ b)``),
 ("lok_rev", ``!n a. lok n a ==> lok n (REVERSE a)``),
 ("lok_firstn", ``!n k a. lok n a ==> lok n (TAKE k a)``),
 ("lok_skipn", ``!n k a. lok n a ==> lok n (DROP k a)``),
 ("eok_combine", ``!n ps vs. lok n vs ==> eok n (combine ps vs)``),
 ("lok_repeat", ``!n v k. vok n v ==> lok n (REPLICATE k v)``),
 ("lok_replace", ``!n i x l. vok n x ==> lok n l ==> lok n (replace_nth i x l)``),
 ("forall_replace", ``!(Q:'a -> bool) i x l. Q x ==> EVERY Q l ==> EVERY Q (replace_nth i x l)``),
 ("lok_nth", ``!n l i v. lok n l ==> nth_opt l i = SOME v ==> vok n v``),
 ("push_ok", ``!P f k c s. control_ok (LENGTH s.heap) c ==> frame_ok (LENGTH s.heap) f ==>
    EVERY (frame_ok (LENGTH s.heap)) k ==> store_ok s ==> wf (push P f k c s)``),
 ("continue_ok", ``!P rest k c s. control_ok (LENGTH s.heap) c ==> lok (LENGTH s.heap) rest ==>
    EVERY (frame_ok (LENGTH s.heap)) k ==> store_ok s ==> wf (continue_with P rest k c s)``),
 ("pout_config_ok", ``!P out rest k s. store_ok s ==> pout_ok s out ==>
    lok (LENGTH s.heap) rest ==> EVERY (frame_ok (LENGTH s.heap)) k ==>
    wf (pout_config P out rest k s)``),
 ("rule_ok", ``!P p args s. profile_ok P ==> store_ok s ==> lok (LENGTH s.heap) args ==>
    presult_ok s (prim_rule P p args s)``),
 ("prim_move_ok", ``!P. profile_ok P ==> !p args rest k s. store_ok s ==>
    lok (LENGTH s.heap) args ==> lok (LENGTH s.heap) rest ==>
    EVERY (frame_ok (LENGTH s.heap)) k ==> move_ok (prim_move P p args rest k s)``),
 ("wf_simple", ``!c k s. control_ok (LENGTH s.heap) c ==>
    EVERY (frame_ok (LENGTH s.heap)) k ==> store_ok s ==>
    wf <|ctl := c; kont := k; mem := s|>``),
 ("call_named_ok", ``!P. profile_ok P ==> !g args k s. store_ok s ==>
    lok (LENGTH s.heap) args ==> EVERY (frame_ok (LENGTH s.heap)) k ==>
    move_ok (call_named P g args k s)``),
 ("apply_value_ok", ``!P. profile_ok P ==> !f args k s. store_ok s ==>
    vok (LENGTH s.heap) f ==> lok (LENGTH s.heap) args ==>
    EVERY (frame_ok (LENGTH s.heap)) k ==> move_ok (apply_value P f args k s)``),
 ("eval_move_ok", ``!P. profile_ok P ==> !rho e k s. store_ok s ==>
    eok (LENGTH s.heap) rho ==> EVERY (frame_ok (LENGTH s.heap)) k ==>
    move_ok (eval_move P rho e k s)``),
 ("ret_move_ok", ``!P. profile_ok P ==> !v f k s. store_ok s ==>
    vok (LENGTH s.heap) v ==> frame_ok (LENGTH s.heap) f ==>
    EVERY (frame_ok (LENGTH s.heap)) k ==> move_ok (ret_move P v f k s)``),
 ("throw_move_ok", ``!x f k s. store_ok s ==> frame_ok (LENGTH s.heap) f ==>
    EVERY (frame_ok (LENGTH s.heap)) k ==> move_ok (throw_move x f k s)``),
 ("next_preserves_wf", ``!P. profile_ok P ==> !c. wf c ==> move_ok (next P c)``),
 ("step_preserves_wf", ``!P. profile_ok P ==> !c l c'. wf c ==> step P c l c' ==> wf c'``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    (id = "forall_replace" orelse null (type_vars_in_term tm))
 then print ("BURI_GOAL KLWellFormed.KLWellFormed." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLWellFormed.KLWellFormed." goals;
val _ = export_theory();
