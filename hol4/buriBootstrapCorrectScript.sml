open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriWireTheory buriEncoderFrontendTheory buriCaptureTagTheory buriNativeValidationTheory buriNativeHelpersTheory buriNativeCompositionTheory buriNativeSimulationTheory buriNativeRuntimeTheory buriNativeCodecTheory buriAdapterCorrectTheory buriBootstrapInputTheory buriNativeTheory;
val _ = new_theory "buriBootstrapCorrect";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["program", "P", "lift", "byte_data", "tag1", "tag_data", "admitted", "depth"];

Definition program_def:
 program = buriBootstrapInput$bootstrap_program ++ buriNativeHelpers$helpers
End

Definition P_def:
 P = buriNative$lookup program
End

Definition byte_data_def:
 byte_data = buriAdapterCorrect$byte_data
End

Definition tag1_def:
 tag1 = buriAdapterCorrect$tag1
End

Datatype:
 node = BNil | BSymbol string | BNumber num | BText string
      | BBoolean bool | BPair node node
End

Definition lift_def:
 (lift BNil = buriNative$Nil) /\
 (lift (BSymbol s) = buriNative$Symbol s) /\
 (lift (BNumber n) = buriNative$Integer (&n)) /\
 (lift (BText s) = buriNative$Text s) /\
 (lift (BBoolean b) = buriNative$Boolean b) /\
 (lift (BPair a b) = buriNative$Pair (lift a) (lift b))
End

Definition tag_data_def:
 (tag_data BNil = buriNativeCodec$DPair (buriNativeCodec$DSymbol "nil") buriNativeCodec$DNil) /\
 (tag_data (BSymbol s) = tag1 "sym" (buriNativeCodec$DSymbol s)) /\
 (tag_data (BNumber n) = tag1 "num" (buriNativeCodec$DInteger (&n))) /\
 (tag_data (BText s) = tag1 "text" (byte_data s)) /\
 (tag_data (BBoolean b) = tag1 "bool" (buriNativeCodec$DInteger (if b then 1 else 0))) /\
 (tag_data (BPair a b) = buriNativeCodec$DPair (buriNativeCodec$DSymbol "pair")
   (buriNativeCodec$DPair (tag_data a) (buriNativeCodec$DPair (tag_data b) buriNativeCodec$DNil)))
End

Definition admitted_def:
 (admitted (BNumber n) = (n <= 256)) /\
 (admitted (BPair a b) = (admitted a /\ admitted b)) /\
 (admitted _ = T)
End

Definition depth_def:
 (depth (BPair a b) = SUC (MAX (depth a) (depth b))) /\
 (depth _ = (1:num))
End

val goals = [
("bytes_correct", ``!s.
   buriNativeComposition$runs P "kl:buri.native-bytes" [buriNative$Text s]
     (buriNativeCodec$native (byte_data s))``),
 ("node_correct", ``!d.
   buriNativeComposition$runs P "kl:buri.native-node" [lift d]
     (buriNativeCodec$native (tag_data d))``),
 ("integer_roundtrip", ``!(n:num). n <= 256 ==>
   buriNativeValidation$parse_integer (buriEncoder$ws (buriNative$spelling (&n))) = SOME (&n)``),
 ("tag_roundtrip", ``!d fuel. admitted d ==> depth d <= fuel ==>
   buriNative$untag fuel (buriNativeCodec$wire (tag_data d)) = SOME (lift d)``),
("machine_correct", ``!d. ?steps.
    buriNativeRuntime$invoke steps program "kl:buri.native-node" [lift d] =
      buriNative$Returned (buriNativeCodec$native (tag_data d))``),
 ("wire_roundtrip", ``!d. admitted d ==> ?tag_steps wire_steps.
    buriNativeRuntime$invoke tag_steps program "kl:buri.native-node" [lift d] =
      buriNative$Returned (buriNativeCodec$native (tag_data d)) /\
    buriNativeRuntime$invoke wire_steps buriSealedInput$sealed_native_program "kl:buri.wire"
      [buriNativeCodec$native (tag_data d)] =
      buriNative$Returned (buriNative$Text (buriNative$native_string
        (buriWire$capture (buriNativeCodec$wire (tag_data d))))) /\
    (case buriWire$decode_text (buriWire$capture (buriNativeCodec$wire (tag_data d))) of
       SOME raw => buriNative$untag (depth d) raw
     | NONE => NONE) = SOME (lift d)``),
 ("booleans_not_symbols", ``!b s. lift (BBoolean b) <> lift (BSymbol s)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL BootstrapCorrect.BootstrapCorrect." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "BootstrapCorrect.BootstrapCorrect." goals;
val _ = export_theory();
