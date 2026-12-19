open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory numposrepTheory ASCIInumbersTheory buriWireTheory
     buriNativeValidationTheory buriEncoderNamesTheory buriEncoderFrontendTheory;
val _ = new_theory "buriCaptureTag";
Definition decimal_def:
 decimal n = buriEncoder$ws (toString n)
End
Definition envelope_def:
 envelope name args = Cons (Atom F name) args
End
Definition one_def:
 one x = Cons x DNil
End
Definition bytes_def:
 (bytes WNil = DNil) /\
 (bytes (WCons c rest) = Cons (Atom T (decimal (buriNativeValidation$octet c))) (bytes rest))
End
Definition tag_def:
 (tag FNil = envelope (buriEncoder$ws "nil") DNil) /\
 (tag (FSym s) = envelope (buriEncoder$ws "sym") (one (Atom F s))) /\
 (tag (FNum n) = envelope (buriEncoder$ws "num") (one (Atom T (decimal n)))) /\
 (tag (FText s) = envelope (buriEncoder$ws "text") (one (bytes s))) /\
 (tag (FPair a b) = envelope (buriEncoder$ws "pair") (Cons (tag a) (one (tag b))))
End
Definition admitted_def:
 (admitted (FNum n) <=> n <= 256) /\
 (admitted (FPair a b) <=> admitted a /\ admitted b) /\
 (admitted _ <=> T)
End
Definition depth_def:
 (depth (FPair a b) = SUC (MAX (depth a) (depth b))) /\
 (depth _ = 1:num)
End
val goals = [
 ("decimal_small", ``!n. n <= 256 ==> small_nat (decimal n) = SOME n``),
 ("bytes_roundtrip", ``!s. byte_string (bytes s) = SOME s``),
 ("tag_roundtrip", ``!d fuel. admitted d ==> depth d <= fuel ==>
     untag fuel (tag d) = SOME d``),
 ("tag_injective", ``!a b. admitted a ==> admitted b ==> tag a = tag b ==> a = b``),
 ("wire_tag_roundtrip", ``!d. admitted d ==>
     ?raw. decode_text (capture (tag d)) = SOME raw /\ untag (depth d) raw = SOME d``),
 ("capture_root_exact", ``!root fuel prog.
     admitted root ==> depth root <= fuel ==>
     capture_program fuel (envelope (buriEncoder$ws "buri-encoder-kl-1") (one (tag root))) = SOME prog ==>
     complete_program fuel root prog /\ nprogram_resolves prog``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL CaptureTag.CaptureTag." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals;
val _ = buriTerm.emit "CaptureTag.CaptureTag." goals;
val _ = export_theory ();
