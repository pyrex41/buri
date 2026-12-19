open HolKernel Parse boolLib bossLib arithmeticTheory listTheory;
val _ = new_theory "buriArithmetic";

Datatype:
  expr = Lit num | Add expr expr | Mul expr expr
End
Datatype:
  code = Halt | Push num code | Plus code | Times code
End
Datatype:
  outcome = Ok (num list) | Fault
End

Definition nadd_def:
  (nadd 0 y = y) /\
  (nadd (SUC x) y = SUC (nadd x y))
End
Definition nmul_def:
  (nmul 0 y = 0) /\
  (nmul (SUC x) y = nadd y (nmul x y))
End
Definition eval_def:
  (eval (Lit n) = n) /\
  (eval (Add a b) = nadd (eval a) (eval b)) /\
  (eval (Mul a b) = nmul (eval a) (eval b))
End
Definition compile_def:
  (compile (Lit n) k = Push n k) /\
  (compile (Add a b) k = compile a (compile b (Plus k))) /\
  (compile (Mul a b) k = compile a (compile b (Times k)))
End
Definition run_def:
  (run Halt s = Ok s) /\
  (run (Push n k) s = run k (n::s)) /\
  (run (Plus k) s =
    case s of y::x::rest => run k (nadd x y::rest) | _ => Fault) /\
  (run (Times k) s =
    case s of y::x::rest => run k (nmul x y::rest) | _ => Fault)
End
Inductive evaluates:
  (!n. evaluates (Lit n) n) /\
  (!a b x y. evaluates a x /\ evaluates b y ==> evaluates (Add a b) (nadd x y)) /\
  (!a b x y. evaluates a x /\ evaluates b y ==> evaluates (Mul a b) (nmul x y))
End

val goals = [
 ("nadd_standard", ``!x y. nadd x y = x + y``),
 ("nmul_standard", ``!x y. nmul x y = x * y``),
 ("compiler_continuation", ``!e k s. run (compile e k) s = run k (eval e :: s)``),
 ("compiler_result", ``!e s. run (compile e Halt) s = Ok (eval e :: s)``),
 ("compiler_no_stack_fault", ``!e s. run (compile e Halt) s <> Fault``),
 ("evaluation_sound", ``!e. evaluates e (eval e)``),
 ("evaluation_complete", ``!e n. evaluates e n ==> eval e = n``),
 ("evaluation_deterministic", ``!e a b. evaluates e a ==> evaluates e b ==> a = b``),
 ("compiler_relational", ``!e n s. evaluates e n ==> run (compile e Halt) s = Ok (n::s)``)
]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL Arithmetic." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "Arithmetic." goals;
val _ = export_theory();
