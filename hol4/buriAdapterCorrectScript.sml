open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriWireTheory buriEncoderTheory buriEncoderFrontendTheory buriCaptureTagTheory buriNativeHelpersTheory buriNativeCompositionTheory buriNativeSimulationTheory buriNativeRuntimeTheory buriNativeCodecTheory buriAdapterInputTheory buriNativeTheory;
val _ = new_theory "buriAdapterCorrect";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["program", "P"];
Definition program_def:
 program = TAKE 2 buriAdapterInput$adapter_program ++ buriNativeHelpers$helpers
End

Definition P_def:
 P = buriNative$lookup program
End

Definition byte_data_def:
 (byte_data "" = buriNativeCodec$DNil) /\
 (byte_data (c::s) = buriNativeCodec$DPair (buriNativeCodec$DInteger (&(ORD c))) (byte_data s))
End

Definition tag1_def:
 tag1 name d = buriNativeCodec$DPair (buriNativeCodec$DSymbol name)
                 (buriNativeCodec$DPair d buriNativeCodec$DNil)
End

Definition tag_data_def:
 (tag_data buriEncoderFrontend$FNil =
    buriNativeCodec$DPair (buriNativeCodec$DSymbol "nil") buriNativeCodec$DNil) /\
 (tag_data (buriEncoderFrontend$FSym s) =
    tag1 "sym" (buriNativeCodec$DSymbol (buriNative$native_string s))) /\
 (tag_data (buriEncoderFrontend$FNum n) =
    tag1 "num" (buriNativeCodec$DInteger (&n))) /\
 (tag_data (buriEncoderFrontend$FText s) =
    tag1 "text" (byte_data (buriNative$native_string s))) /\
 (tag_data (buriEncoderFrontend$FPair a b) =
    buriNativeCodec$DPair (buriNativeCodec$DSymbol "pair")
      (buriNativeCodec$DPair (tag_data a)
        (buriNativeCodec$DPair (tag_data b) buriNativeCodec$DNil)))
End

val goals = [
("bytes_correct", ``!s.
   buriNativeComposition$runs P "kl:buri.kl-bytes" [buriNative$Text s]
     (buriNativeCodec$native (byte_data s))``),
 ("node_correct", ``!d.
   buriNativeComposition$runs P "kl:buri.kl-node" [buriNativeHelpers$lift d]
     (buriNativeCodec$native (tag_data d))``),
 ("decimal_agrees", ``!(n:num). n <= 256 ==>
   buriEncoder$ws (buriNative$spelling (&n)) = buriCaptureTag$decimal n``),
 ("bytes_wire", ``!s.
   buriNativeCodec$wire (byte_data s) = buriCaptureTag$bytes (buriEncoder$ws s)``),
("tag_wire", ``!d. buriCaptureTag$admitted d ==>
    buriNativeCodec$wire (tag_data d) = buriCaptureTag$tag d``),
 ("adapter_machine", ``!d. ?steps.
    buriNativeRuntime$invoke steps program "kl:buri.kl-node" [buriNativeHelpers$lift d] =
    buriNative$Returned (buriNativeCodec$native (tag_data d))``),
 ("adapter_wire_roundtrip", ``!d. buriCaptureTag$admitted d ==> ?tag_steps wire_steps.
    buriNativeRuntime$invoke tag_steps program "kl:buri.kl-node" [buriNativeHelpers$lift d] =
      buriNative$Returned (buriNativeCodec$native (tag_data d)) /\
    buriNativeRuntime$invoke wire_steps buriSealedInput$sealed_native_program "kl:buri.wire"
      [buriNativeCodec$native (tag_data d)] =
      buriNative$Returned (buriNative$Text (buriNative$native_string
        (buriWire$capture (buriCaptureTag$tag d)))) /\
    buriEncoderFrontend$untag (buriCaptureTag$depth d) (buriCaptureTag$tag d) = SOME d``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL AdapterCorrect.AdapterCorrect." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "AdapterCorrect.AdapterCorrect." goals;
val _ = export_theory();
