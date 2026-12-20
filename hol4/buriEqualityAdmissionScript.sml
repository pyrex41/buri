open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory pairTheory buriEqualityTheory buriNativeRuntimeTheory buriEqualityCoreCorrectTheory buriNativeTheory;
val _ = new_theory "buriEqualityAdmission";
val _ = numLib.prefer_num();
Definition natural_def:
 natural (z:int) = if 0 <= z then SOME (Num z) else NONE
End

Definition read_term_def:
 (read_term 0 raw = NONE) /\
 (read_term (SUC n) raw =
   case buriNative$elements raw of
     SOME (Symbol tag::args) =>
       if tag = "var" then
         (case args of [Integer z] => OPTION_MAP EVar (natural z) | _ => NONE)
       else if tag = "const" then
         (case args of [Integer z] => OPTION_MAP EConst (natural z) | _ => NONE)
       else if tag = "app" then
         (case args of
            [a;b] => (case (read_term n a,read_term n b) of
                        (SOME x,SOME y) => SOME (EApp x y)
                      | _ => NONE)
          | _ => NONE)
       else NONE
   | _ => NONE)
End

Definition read_certificate_def:
 (read_certificate 0 raw = NONE) /\
 (read_certificate (SUC n) raw =
   case buriNative$elements raw of
     SOME (Symbol tag::args) =>
       if tag = "refl" then
         (case args of [a] => OPTION_MAP Refl (read_term n a) | _ => NONE)
       else if tag = "sym" then
         (case args of [p] => OPTION_MAP Sym (read_certificate n p) | _ => NONE)
       else if tag = "trans" then
         (case args of
            [p;q] => (case (read_certificate n p,read_certificate n q) of
                        (SOME x,SOME y) => SOME (Trans x y)
                      | _ => NONE)
          | _ => NONE)
       else if tag = "cong" then
         (case args of
            [p;q] => (case (read_certificate n p,read_certificate n q) of
                        (SOME x,SOME y) => SOME (Cong x y)
                      | _ => NONE)
          | _ => NONE)
       else NONE
   | _ => NONE)
End

Definition term_depth_def:
 (term_depth (EVar n) = (1:num)) /\
 (term_depth (EConst n) = 1) /\
 (term_depth (EApp a b) = SUC (MAX (term_depth a) (term_depth b)))
End

Definition certificate_depth_def:
 (certificate_depth (Refl t) = SUC (term_depth t)) /\
 (certificate_depth (Sym p) = SUC (certificate_depth p)) /\
 (certificate_depth (Trans p q) = SUC (MAX (certificate_depth p) (certificate_depth q))) /\
 (certificate_depth (Cong p q) = SUC (MAX (certificate_depth p) (certificate_depth q))) /\
 (certificate_depth (Instance n sigma) = 1)
End

Definition axiom_free_def:
 (axiom_free (Refl t) = T) /\
 (axiom_free (Sym p) = axiom_free p) /\
 (axiom_free (Trans p q) = (axiom_free p /\ axiom_free q)) /\
 (axiom_free (Cong p q) = (axiom_free p /\ axiom_free q)) /\
 (axiom_free (Instance n sigma) = F)
End

(* The admission bound counts every non-pair as one node. *)
val _ = hide "value_size";
Definition value_size_def:
 (value_size (Pair a b) = SUC (value_size a + value_size b)) /\
 (value_size _ = 1)
End

Definition admit_raw_def:
 admit_raw raw = read_certificate (value_size raw) raw
End

Datatype:
 verdict = AcceptedEquation eterm eterm | OutsideCertificateProfile | InvalidDerivation
End

Definition check_raw_def:
 check_raw raw =
   case admit_raw raw of
     NONE => OutsideCertificateProfile
   | SOME p => (case buriEquality$check [] p of
                  SOME (a,b) => AcceptedEquation a b
                | NONE => InvalidDerivation)
End

val goals = [
("elements_canonical", ``!v xs.
   buriNative$elements v = SOME xs ==> v = buriNative$L xs``),
 ("natural_canonical", ``!(z:int) (n:num).
   natural z = SOME n ==> z = &n``),
 ("read_term_canonical", ``!fuel raw t.
   read_term fuel raw = SOME t ==> raw = buriEqualityCoreCorrect$term t``),
 ("read_certificate_canonical", ``!fuel raw p.
   read_certificate fuel raw = SOME p ==> raw = buriEqualityCoreCorrect$certificate p``),
("natural_roundtrip", ``!n. natural (&n:int) = SOME n``),
 ("term_admission_complete", ``!t fuel.
    term_depth t <= fuel ==> read_term fuel (buriEqualityCoreCorrect$term t) = SOME t``),
 ("certificate_admission_complete", ``!p fuel.
    axiom_free p = T ==> certificate_depth p <= fuel ==>
    read_certificate fuel (buriEqualityCoreCorrect$certificate p) = SOME p``),
 ("admitted_native_checker_sound", ``!(constants:num -> 'a) (application:'a -> 'a -> 'a)
    fuel raw p steps a b.
    read_certificate fuel raw = SOME p ==>
    buriNativeRuntime$invoke steps buriEqualityCoreCorrect$program "kl:buri.eq2-derive" [raw] =
    Returned (buriEqualityCoreCorrect$result_value (SOME (a,b))) ==>
    !rho. buriEquality$denote constants application rho a =
          buriEquality$denote constants application rho b``),
("term_depth_size", ``!t.
   term_depth t <= buriEqualityAdmission$value_size (buriEqualityCoreCorrect$term t)``),
 ("certificate_depth_size", ``!p.
   certificate_depth p <= buriEqualityAdmission$value_size (buriEqualityCoreCorrect$certificate p)``),
 ("read_certificate_axiom_free", ``!fuel raw p.
   read_certificate fuel raw = SOME p ==> axiom_free p = T``),
 ("admission_decision_complete", ``!raw fuel p.
   read_certificate fuel raw = SOME p ==> admit_raw raw = SOME p``),
("raw_acceptance_sound", ``!(constants:num -> 'a) (application:'a -> 'a -> 'a) raw a b.
    check_raw raw = AcceptedEquation a b ==>
    !rho. buriEquality$denote constants application rho a =
          buriEquality$denote constants application rho b``),
 ("admitted_native_agreement", ``!raw p.
    admit_raw raw = SOME p ==>
    ?steps. buriNativeRuntime$invoke steps buriEqualityCoreCorrect$program
      "kl:buri.eq2-derive" [raw] =
      buriNative$Returned (buriEqualityCoreCorrect$result_value (buriEquality$check [] p))``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "admitted_native_checker_sound" orelse id = "raw_acceptance_sound" then 1 else 0)
 then print ("BURI_GOAL EqualityAdmission.EqualityAdmission." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityAdmission.EqualityAdmission." goals;
val _ = export_theory();
