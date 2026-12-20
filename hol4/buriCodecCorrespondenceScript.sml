open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriWireTheory buriEncoderTheory buriEncoderSourceTheory buriEncoderNamesTheory buriEncoderSchemeTheory buriEncoderFrontendTheory buriObservedEncoderTheory buriObservedCaptureTheory buriSealedTheory buriSealedInputTheory buriSourceReaderTheory buriNativeRuntimeTheory buriNativeCodecTheory buriAdapterCorrectTheory buriNativeTheory;
val _ = new_theory "buriCodecCorrespondence";
val _ = numLib.prefer_num();
Definition sealed_records_def:
 sealed_records =
   case buriSealed$sealed_unpack buriSealedInput$sealed_text of
     SOME root =>
       (case buriEncoderFrontend$elements root of
          SOME [_;records;_] => SOME records
        | _ => NONE)
   | NONE => NONE
End

(* Restore the Rocq product nesting before selecting the record list. *)
Definition observed_records_def:
 observed_records =
   case OPTION_MAP (\(raw,root,sp,tp). (((raw,root),sp),tp))
          (buriObservedEncoder$observed_check_capture 250 buriObservedCapture$observed_encoder_text) of
     SOME (((_,root),_),_) => SOME root
   | NONE => NONE
End

val goals = [
("exact_compiler_records", ``sealed_records = observed_records``),
 ("compiler_records_present", ``?records.
   sealed_records = SOME records /\ observed_records = SOME records``),
 ("source_to_machine", ``
   buriSourceReader$read encoder_source_text = SOME buriSourceReader$forms /\
   encoder_source_text = buriEncoder$source /\
   sealed_records = observed_records /\
   !d. ?steps.
     buriNativeRuntime$invoke steps buriSealedInput$sealed_native_program "kl:buri.wire" [buriNativeCodec$native d] =
     buriNative$Returned (buriNative$Text (buriNative$native_string (buriWire$capture (buriNativeCodec$wire d))))``),
 ("compiled_output_agrees", ``!raw root sp tp.
   observed_check_capture 250 observed_encoder_text = SOME (raw,root,sp,tp) ==>
   !d fuel v.
   neval fuel sp
     (narguments (nparams (sp EDatum)) (EData (buriNativeCodec$wire d)) (ENumber 0))
     (nexpression (sp EDatum)) = buriEncoder$Returned v ==>
   ?steps.
     v = EText (buriWire$capture (buriNativeCodec$wire d)) /\
     buriNativeRuntime$invoke steps buriSealedInput$sealed_native_program "kl:buri.wire" [buriNativeCodec$native d] =
     buriNative$Returned (buriNative$Text (buriNative$native_string (buriWire$capture (buriNativeCodec$wire d))))``),
("source_machine_total", ``
   buriSourceReader$read buriEncoderSource$encoder_source_text = SOME buriSourceReader$forms /\
   (?raw root sp tp.
      buriObservedEncoder$observed_check_capture 250 buriObservedCapture$observed_encoder_text =
        SOME (raw,root,sp,tp) /\
      (!d. ?fuel steps.
         buriEncoderNames$neval fuel sp
           (buriEncoderNames$narguments (buriEncoderNames$nparams (sp buriEncoder$EDatum))
             (buriEncoder$EData (buriNativeCodec$wire d)) (buriEncoder$ENumber 0))
           (buriEncoderNames$nexpression (sp buriEncoder$EDatum)) =
           buriEncoder$Returned (buriEncoder$EText (buriWire$capture (buriNativeCodec$wire d))) /\
         buriNativeRuntime$invoke steps buriSealedInput$sealed_native_program "kl:buri.wire"
           [buriNativeCodec$native d] =
           buriNative$Returned (buriNative$Text
             (buriNative$native_string (buriWire$capture (buriNativeCodec$wire d))))))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL CodecCorrespondence.CodecCorrespondence." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CodecCorrespondence.CodecCorrespondence." goals;
val _ = export_theory();
