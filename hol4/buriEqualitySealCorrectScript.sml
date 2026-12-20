open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeHelpersTheory buriNativeRuntimeTheory buriNativeSimulationTheory buriEqualityCoreInputTheory buriEqualityCoreCorrectTheory buriEqualityAdmissionTheory buriEqualitySealInputTheory buriEqualityTheory buriObserverEffectsTheory buriNativeTheory;
val _ = new_theory "buriEqualitySealCorrect";
val _ = numLib.prefer_num();

val _ = List.app (ignore o hide) ["records","request","record","imports","root","binding"];
Definition helper_binding_def:
 helper_binding = buriNative$L [buriNative$Symbol "kl:=";
   buriNative$L [buriNative$Symbol "lambda";
     buriNative$L [buriNative$Symbol "x";buriNative$Symbol "y"];
     buriNative$L [buriNative$Symbol "equal?";buriNative$Symbol "x";buriNative$Symbol "y"]]]
End

Definition native_def_def:
 native_def name args b = buriNative$L [buriNative$Symbol "define";buriNative$Pair name args;b]
End

Definition binding_def:
 binding name args b = buriNative$L [name;buriNative$L [buriNative$Symbol "lambda";args;b]]
End

Definition record_def:
 record source name args b = buriNative$L [source;native_def name args b]
End

Definition imports_def:
 imports = ["lambda";"let";"let*";"letrec";"if";"cond";"and";"or";"quote";
            "eq?";"equal?";"null?";"pair?";"car";"cdr";"cons";"list"]
End

Definition request_def:
 request prog = buriNative$L [buriNative$Symbol "eval";
   buriNative$L [buriNative$Symbol "quote";prog];
   buriNative$L [buriNative$Symbol "environment";
     buriNative$L [buriNative$Symbol "quote";
       buriNative$L (buriNative$Symbol "only"::buriNative$L [buriNative$Symbol "chezscheme"]::
                     MAP buriNative$Symbol imports)]]]
End

Definition targets_def:
 targets = (case buriEqualityCoreInput$equality_core_nodes of SOME xs => xs | NONE => [])
End

Definition target_binding_def:
 target_binding target =
   (case buriNative$elements target of
      SOME [buriNative$Symbol "define";buriNative$Pair name args;b] => binding name args b
    | _ => buriNative$Nil)
End

Definition records_def:
 records = buriNative$L (MAP (\target. buriNative$L [buriNative$Nil;target]) targets)
End

Definition capsule_def:
 capsule = buriNative$L [buriNative$Symbol "letrec";
   buriNative$L (helper_binding::MAP target_binding targets);
   buriNative$Symbol "kl:buri.eq2-derive"]
End

Definition capsule_definitions_def:
 capsule_definitions =
   (case buriNativeHelpers$helper_definitions (helper_binding::MAP target_binding targets) of
      SOME ds => ds | NONE => [])
End

Definition activation_operation_def:
 activation_operation activate name args previous =
   case (name,args) of
     ("eval",[req]) => buriObserverEffects$Out (activate req) previous
                         [buriObserverEffects$Activate req (activate req)]
   | _ => buriObserverEffects$Out (buriNative$external name args) previous []
End

Definition root_def:
 root = case buriNative$lookup capsule_definitions "kl:buri.eq2-derive" of
          SOME d => d
        | NONE => buriNative$Def [] (buriNative$Lit buriNative$Nil)
End

Definition member_def:
 member (name:string) scope = MEM name scope
End

(* The local let* recursion closes over the smaller-fuel checker and body. *)
Definition raw_closed_sequence_def:
 (raw_closed_sequence local_check local_body scope [] = local_check scope local_body) /\
 (raw_closed_sequence local_check local_body scope (local_binding::rest) =
   case buriNative$elements local_binding of
     SOME [buriNative$Symbol name;local_initial] =>
       local_check scope local_initial /\ raw_closed_sequence local_check local_body (name::scope) rest
   | _ => F)
End

Definition raw_closed_def:
 (raw_closed 0 = (\scope raw. F)) /\
 (raw_closed (SUC n) = (\scope raw.
   case raw of
     buriNative$Symbol name => member name scope
   | buriNative$Text _ => T
   | buriNative$Integer _ => T
   | buriNative$Boolean _ => T
   | _ => (case buriNative$elements raw of
       SOME [buriNative$Symbol "quote";_] => member "quote" scope
     | SOME [buriNative$Symbol "lambda";args;local_body] =>
         (case buriNative$elements args of
            SOME xs => (case buriNative$names xs of
                          SOME ns => member "lambda" scope /\ raw_closed n (ns ++ scope) local_body
                        | NONE => F)
          | NONE => F)
     | SOME [buriNative$Symbol "let";bindings;local_body] =>
         (case buriNative$elements bindings of
            SOME [local_binding] => (case buriNative$elements local_binding of
              SOME [buriNative$Symbol name;local_initial] =>
                member "let" scope /\ raw_closed n scope local_initial /\ raw_closed n (name::scope) local_body
            | _ => F)
          | _ => F)
     | SOME [buriNative$Symbol "let*";bindings;local_body] =>
         (case buriNative$elements bindings of
            SOME bs => raw_closed_sequence (raw_closed n) local_body scope bs /\ member "let*" scope
          | NONE => F)
     | SOME xs => EVERY (raw_closed n scope) xs
     | NONE => F)))
End

Definition definition_closed_def:
 definition_closed authority raw =
   case buriNative$elements raw of
     SOME [buriNative$Symbol "define";buriNative$Pair (buriNative$Symbol _) args;local_body] =>
       (case buriNative$elements args of
          SOME xs => (case buriNative$names xs of
            SOME ns => raw_closed 100 (ns ++ MAP FST buriEqualityCoreCorrect$program ++ authority) local_body
          | NONE => F)
        | NONE => F)
   | _ => F
End

val goals = [
("captured_definition", ``!name args body.
   buriNative$run 100 equality_seal_program "kl:buri.eq2-seal-definition"
     [native_def name args body] = Returned (binding name args body)``),
 ("captured_four_definition_program", ``!sa sb sc sd na nb nc nd aa ab ac ad ba bb bc bd.
   buriNative$run 100 equality_seal_program "kl:buri.eq2-seal-program"
     [L [record sa na aa ba; record sb nb ab bb; record sc nc ac bc; record sd nd ad bd]] =
   Returned (L [Symbol "letrec";
                L [helper_binding; binding na aa ba; binding nb ab bb; binding nc ac bc; binding nd ad bd];
                Symbol "kl:buri.eq2-derive"])``),
 ("captured_authority_request", ``!program.
   buriNative$run 100 equality_seal_program "kl:buri.eq2-seal-request"
     [program] = Returned (request program)``),
 ("no_io_or_eval_authority", ``
   EXISTS (λs. "eval" = s) imports = F /\
   EXISTS (λs. "set!" = s) imports = F /\
   EXISTS (λs. "open-input-file" = s) imports = F /\
   EXISTS (λs. "load" = s) imports = F``),
("captured_capsule_assembly", ``
    buriNative$run 100 buriEqualitySealInput$equality_seal_program
      "kl:buri.eq2-seal-program" [buriEqualitySealCorrect$records] =
    buriNative$Returned capsule``),
 ("capsule_table_exact", ``capsule_definitions =
    ("kl:=",buriNative$Def ["x";"y"] (buriNative$Call "equal?" [buriNative$Var "x";buriNative$Var "y"])) ::
    buriEqualityCoreInput$equality_core_program``),
 ("minimal_helper_exact", ``buriEqualityCoreCorrect$helpers =
    [("kl:=",buriNative$Def ["x";"y"] (buriNative$Call "equal?" [buriNative$Var "x";buriNative$Var "y"]))]``),
 ("lookup_append", ``!ds es name. buriNative$lookup (ds ++ es) name =
    (case buriNative$lookup ds name of
       SOME d => SOME d
     | NONE => buriNative$lookup es name)``),
("capsule_lookup_agrees", ``!name.
   buriNative$lookup capsule_definitions name =
   buriNative$lookup buriEqualityCoreCorrect$program name``),
 ("runtime_apply_congruence", ``!p q. (!name. p name = q name) ==>
   !name vs k. buriNativeRuntime$apply p name vs k = buriNativeRuntime$apply q name vs k``),
 ("step_program_congruence", ``!p q. (!name. p name = q name) ==>
   !machine. buriNativeRuntime$step p machine = buriNativeRuntime$step q machine``),
 ("execute_program_congruence", ``!fuel p q. (!name. p name = q name) ==>
   !machine. buriNativeRuntime$execute fuel p machine = buriNativeRuntime$execute fuel q machine``),
("sealed_invocation_agrees", ``!steps args.
    buriNativeRuntime$invoke steps capsule_definitions "kl:buri.eq2-derive" args =
    buriNativeRuntime$invoke steps buriEqualityCoreCorrect$program "kl:buri.eq2-derive" args``),
 ("sealed_checker_sound", ``!(constants:num -> 'a) (application:'a -> 'a -> 'a) fuel raw p steps a b.
    buriEqualityAdmission$read_certificate fuel raw = SOME p ==>
    buriNativeRuntime$invoke steps capsule_definitions "kl:buri.eq2-derive" [raw] =
      buriNative$Returned (buriEqualityCoreCorrect$result_value (SOME (a,b))) ==>
    !rho. buriEquality$denote constants application rho a =
          buriEquality$denote constants application rho b``),
 ("captured_native_activation", ``!activate previous.
    (case buriNative$lookup buriEqualitySealInput$equality_seal_program "kl:buri.make-sealed-eq2" of
       SOME d => buriObserverEffects$eval_with 100
         (buriNative$lookup buriEqualitySealInput$equality_seal_program)
         (activation_operation activate)
         (buriNative$arguments (buriNative$params d) [buriEqualitySealCorrect$records])
         (buriNative$body d) previous
     | NONE => buriObserverEffects$Out buriNative$Unsupported previous []) =
    buriObserverEffects$Out (activate (request capsule)) previous
      [buriObserverEffects$Activate (request capsule) (activate (request capsule))]``),
 ("root_binding", ``buriNative$lookup capsule_definitions "kl:buri.eq2-derive" = SOME root /\
    LENGTH (buriNative$params root) = 1``),
("sealed_checker_concurrent_sound",
  ``!(constants:num -> 'a) (application:'a -> 'a -> 'a) raw p a b wa wb.
    buriEqualityAdmission$admit_raw raw = SOME p ==>
    buriNativeRuntime$concurrent_reaches (buriNative$lookup capsule_definitions)
      ((buriNativeRuntime$Enter (buriNative$arguments (buriNative$params root) [raw])
          (buriNative$body root),[]),wa)
      ((buriNativeRuntime$Deliver (buriEqualityCoreCorrect$result_value (SOME (a,b))),[]),wb) ==>
    !rho. buriEquality$denote constants application rho a =
          buriEquality$denote constants application rho b``),
 ("raw_identifier_closure",
  ``EVERY (definition_closed imports) targets = T /\
    raw_closed 100 (MAP FST buriEqualityCoreCorrect$program ++ imports)
      (L [Symbol "lambda"; L [Symbol "x"; Symbol "y"];
          L [Symbol "equal?"; Symbol "x"; Symbol "y"]]) = T``),
 ("missing_cond_is_detected",
  ``EVERY (definition_closed (FILTER (\name. ~(name = "cond")) imports)) targets = F``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso length (type_vars_in_term tm) = (if id = "sealed_checker_sound" orelse id = "sealed_checker_concurrent_sound" then 1 else 0)
 then print ("BURI_GOAL EqualitySealCorrect.EqualitySealCorrect." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualitySealCorrect.EqualitySealCorrect." goals;
val _ = export_theory();
