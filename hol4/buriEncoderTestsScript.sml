open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriWireTheory buriEncoderTheory;
val _ = new_theory "buriEncoderTests";
val goals = [
 ("encoder_no_fuel", ``eval 0 [] (ELit (EText (ws ""))) = Exhausted``),
 ("encoder_lazy_branch", ``eval 2 [] (EIf (ELit (EBoolean T)) (text (ws "ok")) (unary Head dummy)) =
    Returned (EText (ws "ok"))``),
 ("encoder_byte_boundary", ``eval 100 [ENumber 128;ENumber 8] (encbody EByte) =
    Returned (EText (ws "00000001"))``),
 ("encoder_string_boundary", ``eval 100 [EText (ws "A");ENumber 0] (encbody EStr) =
    Returned (EText (ws "1100000100"))``),
 ("encoder_nonbyte_refused", ``primitive ByteRange (ENumber 256) (ENumber 0) = SOME (EBoolean F)``),
 ("encoder_bad_projection", ``primitive Head (EText (ws "x")) (ENumber 0) = NONE``),
 ("encoder_numeric_atom", ``eval 100 [EData (Atom T (ws "1"));ENumber 0] (encbody EDatum) =
    Returned (EText (ws "0111100011000"))``),
 ("encoder_symbol_atom", ``eval 100 [EData (Atom F (ws "1"));ENumber 0] (encbody EDatum) =
    Returned (EText (ws "0101100011000"))``),
 ("encoder_invalid_condition", ``eval 2 [] (EIf dummy (text (ws "a")) (text (ws "b"))) = Stuck``),
 ("encoder_left_to_right_failure", ``eval 3 [] (EOp Cat (unary Head dummy)
     (ECall EDatum (ELit (EData DNil)) dummy)) = Stuck``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL EncoderTests." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "EncoderTests." goals;
val _ = export_theory();
