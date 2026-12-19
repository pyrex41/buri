open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory stringTheory;
val _ = new_theory "buriCLPortGuard";

Datatype:
  sexp = Sym string | Text string | Nil | Pair sexp sexp
End
Definition sexp_list_def:
  (sexp_list [] = Nil) /\
  (sexp_list (x::xs) = Pair x (sexp_list xs))
End
Definition cl_def:
  cl s = Sym ("COMMON-LISP:" ++ s)
End
Definition sh_def:
  sh s = Sym ("SHEN:" ++ s)
End
Definition call_def:
  call f xs = Pair f (sexp_list xs)
End
Definition quote_def:
  quote x = call (cl "QUOTE") [x]
End
Definition expected_def:
 expected = call (cl "DEFUN") [sh "shen-cl.true?"; sexp_list [sh "X"];
   call (cl "COND")
    [sexp_list [call (cl "EQ") [quote (sh "true"); sh "X"]; quote (cl "T")];
     sexp_list [call (cl "EQ") [quote (sh "false"); sh "X"]; Nil];
     sexp_list [cl "T"; call (sh "simple-error")
       [call (cl "FORMAT") [Nil; Text "boolean expected: not ~A~%"; sh "X"]]]]]
End
Definition sexp_eq_def:
 (sexp_eq (Sym a) (Sym b) = (a = b)) /\
 (sexp_eq (Text a) (Text b) = (a = b)) /\
 (sexp_eq Nil Nil = T) /\
 (sexp_eq (Pair a b) (Pair c d) = (sexp_eq a c /\ sexp_eq b d)) /\
 (sexp_eq _ _ = F)
End
Definition admitted_def:
  admitted root = sexp_eq root expected
End
Datatype:
 value = ShenTrue | ShenFalse | Other num | HostTrue | HostNil | Diagnostic
End
Datatype:
 result = Returned value | BooleanError | Unsupported
End
Definition input_def:
  input n = Other n
End
Definition eq_value_def:
 (eq_value ShenTrue ShenTrue = T) /\
 (eq_value ShenFalse ShenFalse = T) /\
 (eq_value HostTrue HostTrue = T) /\
 (eq_value HostNil HostNil = T) /\
 (eq_value _ _ = F)
End
Definition eval_def:
 (eval 0 x e = Unsupported) /\
 (eval (SUC fuel) x e =
  if e = Nil then Returned HostNil else
  if e = sh "X" then Returned x else
  if e = cl "T" then Returned HostTrue else
  if e = quote (sh "true") then Returned ShenTrue else
  if e = quote (sh "false") then Returned ShenFalse else
  if e = quote (cl "T") then Returned HostTrue else
  if e = call (cl "COND") [] then Returned HostNil else
  if e = call (cl "FORMAT") [Nil; Text "boolean expected: not ~A~%"; sh "X"]
  then Returned Diagnostic else
  case e of
    Pair f args =>
      if f = cl "EQ" then
       (case args of Pair a (Pair b Nil) =>
          (case (eval fuel x a,eval fuel x b) of
             (Returned va,Returned vb) => Returned (if eq_value va vb then HostTrue else HostNil)
           | (BooleanError,_) => BooleanError | (_,BooleanError) => BooleanError
           | _ => Unsupported)
        | _ => Unsupported)
      else if f = cl "COND" then
       (case args of Pair (Pair test (Pair yes Nil)) rest =>
          (case eval fuel x test of
             Returned HostNil => eval fuel x (Pair (cl "COND") rest)
           | Returned _ => eval fuel x yes
           | BooleanError => BooleanError | Unsupported => Unsupported)
        | _ => Unsupported)
      else if f = sh "simple-error" then
       (case args of Pair message Nil =>
          (case eval fuel x message of Returned Diagnostic => BooleanError | _ => Unsupported)
        | _ => Unsupported)
      else Unsupported
  | _ => Unsupported)
End
Definition body_def:
 body root = case root of
   Pair f (Pair g (Pair args (Pair b Nil))) =>
     if f = cl "DEFUN" /\ g = sh "shen-cl.true?" /\ args = sexp_list [sh "X"]
     then SOME b else NONE
 | _ => NONE
End
Definition run_def:
  run root x = case body root of SOME b => eval 20 x b | NONE => Unsupported
End
Definition strict_guard_def:
 (strict_guard ShenTrue = Returned HostTrue) /\
 (strict_guard ShenFalse = Returned HostNil) /\
 (strict_guard _ = BooleanError)
End
Definition source_if_def:
 source_if x s yes no bad = case x of ShenTrue => yes s | ShenFalse => no s | _ => bad s
End
Definition compiled_if_def:
 compiled_if root x s yes no bad =
  case run root x of Returned HostTrue => SOME (yes s) | Returned HostNil => SOME (no s)
  | BooleanError => SOME (bad s) | _ => NONE
End

val goals = [
 ("CLPortGuard.CLPortGuard.sexp_eq_sound", ``!a b. sexp_eq a b ==> a = b``),
 ("CLPortGuard.CLPortGuard.admission_exact", ``!root. admitted root ==> root = expected``),
 ("CLPortGuard.CLPortGuard.actual_guard_refinement", ``!root x. admitted root ==> run root x = strict_guard x``),
 ("CLPortGuard.CLPortGuard.conditional_refinement", ``!root x (s:'s) (yes:'s -> 'r) (no:'s -> 'r) (bad:'s -> 'r).
   admitted root ==> compiled_if root x s yes no bad = SOME (source_if x s yes no bad)``),
 ("CLPortGuard.CLPortGuard.other_values_rejected", ``!root n. admitted root ==> run root (Other n) = BooleanError``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm)
  then print ("BURI_GOAL " ^ id ^ " UNKNOWN\n") else raise Fail id) goals;
val _ = buriTerm.emit "" goals;
val _ = export_theory();
