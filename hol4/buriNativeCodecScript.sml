open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriWireTheory buriEncoderTheory buriNativeTheory buriNativeCompositionTheory buriNativeSimulationTheory buriNativeRuntimeTheory buriNativeHelpersTheory buriSealedInputTheory;
val _ = new_theory "buriNativeCodec";
val _ = numLib.prefer_num();
Definition P_def:
 P = buriNative$lookup buriSealedInput$sealed_native_program
End

val _ = hide "DNil";
Datatype:
 datum = DNil | DInteger int | DSymbol string | DPair datum datum
End

Definition native_def:
 (native DNil = buriNative$Nil) /\
 (native (DInteger z) = buriNative$Integer z) /\
 (native (DSymbol s) = buriNative$Symbol s) /\
 (native (DPair a b) = buriNative$Pair (native a) (native b))
End

Definition wire_def:
 (wire DNil = buriWire$DNil) /\
 (wire (DInteger z) = buriWire$Atom T (buriEncoder$ws (buriNative$spelling z))) /\
 (wire (DSymbol s) = buriWire$Atom F (buriEncoder$ws s)) /\
 (wire (DPair a b) = buriWire$Cons (wire a) (wire b))
End

val goals = [
("helper_divide", ``!n d v.
   buriNativeHelpers$invoke "non-rational-/" [Integer n; Integer d] = Returned v ==>
   buriNativeComposition$runs P "non-rational-/" [Integer n; Integer d] v``),
 ("helper_floor", ``!v w.
   buriNativeHelpers$invoke "kl:floor" [v] = Returned w ==>
   buriNativeComposition$runs P "kl:floor" [v] w``),
 ("half", ``!rho e n.
   buriNativeComposition$executes P rho e (Integer (&n)) ==>
   buriNativeComposition$executes P rho
     (Call "kl:floor" [Call "non-rational-/" [e; Lit (Integer 2)]])
     (Integer (&(n DIV 2)))``),
 ("helper_equal", ``!n m.
   buriNativeComposition$runs P "kl:=" [Integer n; Integer m] (Boolean (n = m))``),
("nat_even", ``!n. ((&n:int) = (&(n DIV 2):int) * 2) = (n = (n DIV 2) * 2)``),
 ("nat_prev", ``!n. (&(SUC n):int) - 1 = &n``),
 ("byte_correct", ``!count n. buriNativeComposition$runs P "kl:buri.wire-byte"
    [buriNative$Integer (&n); buriNative$Integer (&count)]
    (buriNative$Text (buriNative$native_string
       (buriWire$bit_text (buriEncoder$byte_bits n count))))``),
 ("char_range", ``!c. ((&(ORD c):int) >= 0) = T /\ ((&(ORD c):int) < 256) = T``),
("string_tail", ``!(c:char) (s:string).
   TAKE (Num (&(LENGTH (c::s)) - 1)) (DROP 1 (c::s)) = s``),
 ("string_correct", ``!s.
   buriNativeComposition$runs P "kl:buri.wire-string" [buriNative$Text s]
     (buriNative$Text (buriNative$native_string (buriWire$bit_text
       (buriWire$string_bits (buriEncoder$ws s)))))``),
 ("integer_spelling", ``!z.
   buriNativeComposition$runs P "kl:str" [buriNative$Integer z]
     (buriNative$Text (buriNative$spelling z))``),
 ("symbol_spelling", ``!s.
   buriNativeComposition$runs P "kl:str" [buriNative$Symbol s] (buriNative$Text s)``),
("datum_correct", ``!d.
    buriNativeComposition$runs P "kl:buri.wire" [native d]
      (buriNative$Text (buriNative$native_string (buriWire$capture (wire d))))``),
 ("evaluator_correct", ``!d. ?fuel.
    buriNative$run fuel buriSealedInput$sealed_native_program "kl:buri.wire" [native d] =
    buriNative$Returned (buriNative$Text (buriNative$native_string (buriWire$capture (wire d))))``),
 ("machine_correct", ``!d. ?steps.
    buriNativeRuntime$invoke steps buriSealedInput$sealed_native_program "kl:buri.wire" [native d] =
    buriNative$Returned (buriNative$Text (buriNative$native_string (buriWire$capture (wire d))))``),
 ("machine_start_correct", ``!d. ?steps.
    buriNativeRuntime$execute steps P (buriSealedInput$sealed_start (native d)) =
    buriNative$Returned (buriNative$Text (buriNative$native_string (buriWire$capture (wire d))))``),
("concurrent_correct", ``!d wa wb out.
   buriNativeRuntime$concurrent_reaches P
     (buriSealedInput$sealed_start (native d),wa)
     ((buriNativeRuntime$Deliver (buriNative$Text out),[]),wb) ==>
   out = buriNative$native_string (buriWire$capture (wire d))``),
 ("machine_roundtrip", ``!d steps out.
   buriNativeRuntime$execute steps P (buriSealedInput$sealed_start (native d)) =
     buriNative$Returned (buriNative$Text out) ==>
   buriWire$decode_text (buriEncoder$ws out) = SOME (wire d)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeCodec.NativeCodec." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeCodec.NativeCodec." goals;
val _ = export_theory();
