open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriIOReadInputTheory buriObserverPipelineTheory buriNativeTheory buriObserverEffectsTheory;
val _ = new_theory "buriIOReadCorrect";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["P", "operation", "invoke", "rho"];
Definition P_def:
 P = buriNative$lookup buriIOReadInput$io_read_program
End

Definition operation_def:
 operation home (read:string -> computation) name args =
   case (name,args) of
     ("kl:value",[buriNative$Symbol "*home-directory*"]) =>
       buriObserverEffects$ret (buriNative$Text home)
   | ("read-file-as-string",[buriNative$Text path]) => read path
   | _ => buriObserverEffects$return_result (buriNative$external name args)
End

Definition rho_def:
 rho path = buriNative$arguments ["V5960"] [buriNative$Text path]
End

Definition invoke_def:
 invoke home read path previous =
   case buriIOReadCorrect$P "kl:read-file-as-string" of
     SOME d => buriObserverEffects$eval_with 4 buriIOReadCorrect$P
       (buriIOReadCorrect$operation home read)
       (buriNative$arguments (buriNative$params d) [buriNative$Text path])
       (buriNative$body d) previous
   | NONE => buriObserverEffects$Out buriNative$Unsupported previous []
End

Definition path_expression_def:
 path_expression = buriNative$Call "string-append"
   [buriNative$Call "kl:value" [buriNative$Lit (buriNative$Symbol "*home-directory*")];
    buriNative$Var "V5960"]
End

val goals = [
("captured_path_construction", ``!home read path previous.
   buriObserverEffects$eval_with 3 P (operation home read) (rho path) path_expression previous =
   Out (Returned (Text (home ++ path))) previous []``),
 ("captured_read_forwards_exactly", ``!home read path previous.
   invoke home read path previous = read (home ++ path) previous``),
 ("native_read_contract_suffices", ``!home read path previous text.
   read (home ++ path) previous =
     Out (Returned (Text text)) previous [ReadFile (Text (home ++ path)) (Text text)] ==>
   invoke home read path previous =
     Out (Returned (Text text)) previous [ReadFile (Text (home ++ path)) (Text text)]``),
 ("native_read_failure_propagates", ``!home read path previous failure updated events.
   read (home ++ path) previous = Out failure updated events ==>
   invoke home read path previous = Out failure updated events``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL IOReadCorrect.IOReadCorrect." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "IOReadCorrect.IOReadCorrect." goals;
val _ = export_theory();
