open HolKernel Parse boolLib bossLib listTheory stringTheory buriWireTheory buriEncoderTheory;
val _ = new_theory "buriEncoderSource";

(* Embed the pinned input as a literal. No source parsing or execution. *)
val input = BinIO.openIn "wire.shen";
val bytes = BinIO.inputN (input,672);
val _ = BinIO.closeIn input;
val _ = if Word8Vector.length bytes = 671 andalso
           Word8Vector.all (fn b => b < 0w128) bytes then ()
        else raise Fail "unexpected encoder input";
val literal = stringSyntax.fromMLstring (Byte.bytesToString bytes);
val encoder_source_text_def =
  Define `encoder_source_text = ws ^literal`;

val goals = [
 ("encoder_source_exact", ``encoder_source_text = source``),
 ("source_linked_encoder", ``encoder_source_text = source /\
   (!d. evaluates [EData d; ENumber 0] (encbody EDatum) (EText (capture d)))``),
 ("source_linked_roundtrip", ``encoder_source_text = source /\
   (!d out. evaluates [EData d; ENumber 0] (encbody EDatum) (EText out) ==>
            decode_text out = SOME d)``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL EncoderSource." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals;
val _ = buriTerm.emit "EncoderSource." goals;
val _ = export_theory();
