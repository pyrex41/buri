open HolKernel Parse boolLib bossLib integerTheory intLib listTheory optionTheory stringTheory
     buriWireTheory buriEncoderTheory buriEncoderNamesTheory buriEncoderFrontendTheory;
val _ = new_theory "buriEncoderFrontendTests";
Definition list_node_def:
 list_node xs = FOLDR FPair FNil xs
End
Definition raw_list_def:
 raw_list xs = FOLDR Cons DNil xs
End
val goals = [
 ("frontend_alpha_scope", ``(case frontend_decode 20
   (list_node [FSym (ws "let");FSym (ws "W7");FNum 8;FSym (ws "W7")]) of
   SOME e => nresolve [ws "V9"] e | NONE => NONE) =
   SOME (ELet (ELit (ENumber 8)) (EVar 0))``),
 ("frontend_shadowing", ``nresolve [ws "X"] (NBind (ws "X") (NVariable (ws "X"))
   (NVariable (ws "X"))) = SOME (ELet (EVar 0) (EVar 0))``),
 ("frontend_unbound", ``nresolve [ws "X"] (NVariable (ws "Y")) = NONE``),
 ("frontend_duplicate_parameters", ``params EByte (list_node [FSym (ws "X");FSym (ws "X")]) = NONE``),
 ("frontend_wrong_arity", ``params EByte (list_node [FSym (ws "X")]) = NONE``),
 ("frontend_wrong_name", ``decode_definition 20 EByte
   (list_node [FSym (ws "defun");FSym (ws "other");list_node [FSym (ws "X");FSym (ws "Y")];FText (ws "")]) = NONE``),
 ("frontend_unknown_call", ``frontend_decode 20 (list_node [FSym (ws "eval-kl");FSym (ws "X")]) = NONE``),
 ("frontend_changed_divisor", ``frontend_decode 20 (list_node [FSym (ws "floor");
   list_node [FSym (ws "/");FSym (ws "X");FNum 3]]) = NONE``),
 ("frontend_mixed_range", ``frontend_decode 20 (list_node [FSym (ws "and");
   list_node [FSym (ws ">=");FSym (ws "X");FNum 0];
   list_node [FSym (ws "<");FSym (ws "Y");FNum 256]]) = NONE``),
 ("frontend_effectful_range", ``frontend_decode 20 (list_node [FSym (ws "and");
   list_node [FSym (ws ">=");list_node [FSym (ws "buri.wire");FSym (ws "X")];FNum 0];
   list_node [FSym (ws "<");FSym (ws "X");FNum 256]]) = NONE``),
 ("frontend_text_tag", ``untag 20 (raw_list [Atom F (ws "text");raw_list [Atom T (ws "48")]]) =
   SOME (FText (ws "0"))``),
 ("frontend_symbol_tag", ``untag 20 (raw_list [Atom F (ws "sym");Atom F (ws "0")]) = SOME (FSym (ws "0"))``),
 ("frontend_nonbyte", ``byte_string (raw_list [Atom T (ws "256")]) = NONE``),
 ("frontend_extra_definition", ``check_program 20 (list_node [FNil;FNil;FNil;FNil]) = NONE``),
 ("frontend_no_fuel", ``untag 0 (raw_list [Atom F (ws "nil")]) = NONE``),
 ("frontend_wrong_profile", ``capture_program 20 (raw_list [Atom F (ws "wrong");DNil]) = NONE``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EncoderFrontendTests." ^ id ^ " UNKNOWN\n") else raise Fail id) goals;
val _ = buriTerm.emit "EncoderFrontendTests." goals;

(* Regression probes, independent of registration and never saved as proofs. *)
fun probe tm = if aconv (rhs (concl (EVAL tm))) T then () else (print_term (rhs (concl (EVAL tm))); raise Fail "frontend probe");
val _ = List.app probe [
 ``frontend_decode 3 (list_node [FSym (ws "floor");list_node [FSym (ws "/");FSym (ws "A");FNum 2]]) =
    SOME (NPrimitive Half (NVariable (ws "A")) unused)``,
 ``frontend_decode 3 (list_node [FSym (ws "and");list_node [FSym (ws ">=");FSym (ws "A");FNum 0];
    list_node [FSym (ws "<");FSym (ws "A");FNum 256]]) =
    SOME (NPrimitive ByteRange (NVariable (ws "A")) unused)``,
 ``untag 2 (raw_list [Atom F (ws "pair");raw_list [Atom F (ws "nil")];raw_list [Atom F (ws "num");Atom T (ws "256")]]) =
    SOME (FPair FNil (FNum 256))``,
 ``untag 1 (raw_list [Atom F (ws "num");Atom T (ws "257")]) = NONE``,
 ``decode_definition 3 EByte (list_node [FSym (ws "defun");FSym (ws "buri.wire-byte");
   list_node [FSym (ws "A");FSym (ws "B")];FSym (ws "B")]) =
   SOME (NDefn [ws "A";ws "B"] (NVariable (ws "B")))``];
val _ = export_theory ();
