open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeHelpersTheory buriEqualityInductionOracleTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionKernelInputTheory
     buriKLambdaEvaluatorInputTheory buriNativeTheory;
val _ = new_theory "buriKLambdaEvaluatorCapture";

Definition runtime_names_def:
 runtime_names = ["kl:=";"kl:_scm.assert-boolean";"kl:symbol?";"kl:str"]
End
Definition runtime_def:
 runtime = FILTER (\d. MEM (FST d) runtime_names) helpers ++
   [("kl:not",Def ["x"] (If (Var "x") (Lit (Boolean F)) (Lit (Boolean T))))]
End
Definition program_def:
 program = e2e07_klambda_program ++ eq1_base_program ++ eq1_kernel_program ++ runtime
End
Definition names_def:
 names = MAP FST program
End
Definition defined_def:
 defined s = MEM s names
End
Definition uniqueb_def:
 (uniqueb ([]:string list) = T) /\
 (uniqueb (x::xs) = (~MEM x xs /\ uniqueb xs))
End
Definition ask_def:
 ask = oracle program defined
End
Definition def_of_def:
 def_of name = case lookup program name of SOME d => d | NONE => Def [] (Lit Nil)
End

Datatype:
 rv = RInt int | RBool bool | RStr string | RSym string | RNil
    | RPair rv rv | RClosure string term ((string # rv) list)
    | RFunction string (rv list) | RThunk term ((string # rv) list) ;
 term = TLit rv | TVar string | TGlobal string | TLambda string term
      | TApply term term | TLet string term term | TIf term term term
      | TPrim string (term list) | TRaise term | TTrap term term
      | TFreeze term | TThaw term
End

(* Traverse the three nested lists explicitly for structural recursion. *)
Definition enc_def:
 (enc (RInt z) = L [Symbol "int"; Integer z]) /\
 (enc (RBool b) = L [Symbol "bool"; Boolean b]) /\
 (enc (RStr s) = L [Symbol "str"; Text s]) /\
 (enc (RSym s) = L [Symbol "sym"; Symbol s]) /\
 (enc (RNil) = Symbol "nil") /\
 (enc (RPair a d) = L [Symbol "pair"; enc a; enc d]) /\
 (enc (RClosure x e env) = L [Symbol "closure"; Symbol x; enc_term e; L (enc_bindings env)]) /\
 (enc (RFunction f args) = L [Symbol "function"; Symbol f; L (enc_values args)]) /\
 (enc (RThunk e env) = L [Symbol "thunk"; enc_term e; L (enc_bindings env)]) /\
 (enc_term (TLit d) = L [Symbol "literal"; enc d]) /\
 (enc_term (TVar x) = L [Symbol "var"; Symbol x]) /\
 (enc_term (TGlobal x) = L [Symbol "global"; Symbol x]) /\
 (enc_term (TLambda x b) = L [Symbol "lambda"; Symbol x; enc_term b]) /\
 (enc_term (TApply f a) = L [Symbol "apply"; enc_term f; enc_term a]) /\
 (enc_term (TLet x a b) = L [Symbol "let"; Symbol x; enc_term a; enc_term b]) /\
 (enc_term (TIf c a b) = L [Symbol "if"; enc_term c; enc_term a; enc_term b]) /\
 (enc_term (TPrim prim args) = L [Symbol "primitive"; Symbol prim; L (enc_terms args)]) /\
 (enc_term (TRaise e) = L [Symbol "raise"; enc_term e]) /\
 (enc_term (TTrap e h) = L [Symbol "trap"; enc_term e; enc_term h]) /\
 (enc_term (TFreeze e) = L [Symbol "freeze"; enc_term e]) /\
 (enc_term (TThaw e) = L [Symbol "thaw"; enc_term e]) /\
 (enc_bindings [] = []) /\
 (enc_bindings ((x,v)::xs) = L [Symbol x; enc v]::enc_bindings xs) /\
 (enc_values [] = []) /\
 (enc_values (v::vs) = enc v::enc_values vs) /\
 (enc_terms [] = []) /\
 (enc_terms (e::es) = enc_term e::enc_terms es)
Termination
 WF_REL_TAC `measure (λz. case z of
   INL v => rv_size v
 | INR (INL e) => term_size e
 | INR (INR (INL xs)) => rv1_size xs
 | INR (INR (INR (INL vs))) => rv3_size vs
 | INR (INR (INR (INR es))) => rv4_size es)` >>
 simp [DB.fetch "-" "rv_size_def"]
End
Definition enc_env_def:
 enc_env env = L (MAP (\p. L [Symbol (FST p); enc (SND p)]) env)
End

Datatype:
 verdict = WRet rv | WRaise string | WBudget | WUnsupported
End
Definition enc_verdict_def:
 (enc_verdict (WRet v) = L [Symbol "returned"; enc v]) /\
 (enc_verdict (WRaise m) = L [Symbol "raised"; Text m]) /\
 (enc_verdict WBudget = L [Symbol "unknown"; Symbol "evaluation-budget"]) /\
 (enc_verdict WUnsupported = L [Symbol "unsupported"; Symbol "closure-equality"])
End
Datatype:
 args_verdict = AVals (rv list) | AFail verdict
End
Definition enc_args_def:
 (enc_args (AVals vs) = L [Symbol "arguments"; L (MAP enc vs)]) /\
 (enc_args (AFail w) = enc_verdict w)
End
Definition gate_def:
 gate (z:int) r = if z = 0 then SOME (enc_verdict WBudget) else r
End
Definition assoc_def:
 (assoc (x:string) [] = (NONE:rv option)) /\
 (assoc x ((y,v)::env) = if x = y then SOME v else assoc x env)
End

Definition d_eval_def:
 d_eval = def_of "kl:buri.eval"
End
Definition d_lookup_value_def:
 d_lookup_value = def_of "kl:buri.lookup-value"
End
Definition d_eval_let_def:
 d_eval_let = def_of "kl:buri.eval-let"
End
Definition d_eval_if_def:
 d_eval_if = def_of "kl:buri.eval-if"
End
Definition d_eval_function_def:
 d_eval_function = def_of "kl:buri.eval-function"
End
Definition d_eval_argument_def:
 d_eval_argument = def_of "kl:buri.eval-argument"
End
Definition d_apply_value_def:
 d_apply_value = def_of "kl:buri.apply-value"
End
Definition d_eval_args_def:
 d_eval_args = def_of "kl:buri.eval-args"
End
Definition d_eval_args_first_def:
 d_eval_args_first = def_of "kl:buri.eval-args-first"
End
Definition d_eval_args_rest_def:
 d_eval_args_rest = def_of "kl:buri.eval-args-rest"
End
Definition d_eval_primitive_def:
 d_eval_primitive = def_of "kl:buri.eval-primitive"
End
Definition d_primitive_def:
 d_primitive = def_of "kl:buri.primitive"
End
Definition d_eval_raise_def:
 d_eval_raise = def_of "kl:buri.eval-raise"
End
Definition d_eval_trap_def:
 d_eval_trap = def_of "kl:buri.eval-trap"
End
Definition d_eval_handler_def:
 d_eval_handler = def_of "kl:buri.eval-handler"
End
Definition d_literal_def:
 d_literal = def_of "kl:buri.literal?"
End
Definition d_get_def:
 d_get = def_of "kl:buri.get"
End
Definition d_equal_def:
 d_equal = def_of "kl:="
End
Definition d_assert_def:
 d_assert = def_of "kl:_scm.assert-boolean"
End
Definition d_evaluate_def:
 d_evaluate = def_of "kl:buri.evaluate"
End
Definition d_fnv_def:
 d_fnv = def_of "kl:buri.function-value?"
End
Definition d_equal_fn_def:
 d_equal_fn = def_of "kl:buri.equal"
End
Definition d_equal_pair_def:
 d_equal_pair = def_of "kl:buri.equal-pair"
End
Definition d_equal_leaf_def:
 d_equal_leaf = def_of "kl:buri.equal-leaf"
End
Definition d_eq_verdict_def:
 d_eq_verdict = def_of "kl:buri.equality-verdict"
End
Definition d_fewer_def:
 d_fewer = def_of "kl:buri.fewer?"
End
Definition d_apply_global_def:
 d_apply_global = def_of "kl:buri.apply-global"
End
Definition d_apply_bound_def:
 d_apply_bound = def_of "kl:buri.apply-bound"
End
Definition d_eval_thaw_def:
 d_eval_thaw = def_of "kl:buri.eval-thaw"
End
Definition d_definition_def:
 d_definition = def_of "kl:buri.definition"
End
Definition d_zip_def:
 d_zip = def_of "kl:buri.zip"
End
Definition d_zip_h_def:
 d_zip_h = def_of "kl:buri.zip-h"
End
Definition d_append_def:
 d_append = def_of "kl:buri.append"
End

val goals = [
 ("defined_lookup", ``!s. defined s = IS_SOME (lookup program s)``),
 ("program_names_unique", ``uniqueb names = T``),
 ("ask_unfold", ``!k s vs d. lookup program s = SOME d ==>
    ask (SUC k) s vs = if LENGTH (params d) = LENGTH vs then
      step defined (ask k) (arguments (params d) vs) (body d) else NONE``),
 ("ask_zero", ``!s vs. ask 0 s vs = NONE``),
 ("native_run_ask", ``!n name args r. run n program name args = Returned r ==>
    ask (SUC n) name args = SOME r``),
 ("d_eval_lk", ``lookup program "kl:buri.eval" = SOME d_eval``),
 ("d_lookup_value_lk", ``lookup program "kl:buri.lookup-value" = SOME d_lookup_value``),
 ("d_eval_let_lk", ``lookup program "kl:buri.eval-let" = SOME d_eval_let``),
 ("d_eval_if_lk", ``lookup program "kl:buri.eval-if" = SOME d_eval_if``),
 ("d_eval_function_lk", ``lookup program "kl:buri.eval-function" = SOME d_eval_function``),
 ("d_eval_argument_lk", ``lookup program "kl:buri.eval-argument" = SOME d_eval_argument``),
 ("d_apply_value_lk", ``lookup program "kl:buri.apply-value" = SOME d_apply_value``),
 ("d_eval_args_lk", ``lookup program "kl:buri.eval-args" = SOME d_eval_args``),
 ("d_eval_args_first_lk", ``lookup program "kl:buri.eval-args-first" = SOME d_eval_args_first``),
 ("d_eval_args_rest_lk", ``lookup program "kl:buri.eval-args-rest" = SOME d_eval_args_rest``),
 ("d_eval_primitive_lk", ``lookup program "kl:buri.eval-primitive" = SOME d_eval_primitive``),
 ("d_primitive_lk", ``lookup program "kl:buri.primitive" = SOME d_primitive``),
 ("d_eval_raise_lk", ``lookup program "kl:buri.eval-raise" = SOME d_eval_raise``),
 ("d_eval_trap_lk", ``lookup program "kl:buri.eval-trap" = SOME d_eval_trap``),
 ("d_eval_handler_lk", ``lookup program "kl:buri.eval-handler" = SOME d_eval_handler``),
 ("d_literal_lk", ``lookup program "kl:buri.literal?" = SOME d_literal``),
 ("d_get_lk", ``lookup program "kl:buri.get" = SOME d_get``),
 ("d_equal_lk", ``lookup program "kl:=" = SOME d_equal``),
 ("d_assert_lk", ``lookup program "kl:_scm.assert-boolean" = SOME d_assert``),
 ("d_evaluate_lk", ``lookup program "kl:buri.evaluate" = SOME d_evaluate``),
 ("d_fnv_lk", ``lookup program "kl:buri.function-value?" = SOME d_fnv``),
 ("d_equal_fn_lk", ``lookup program "kl:buri.equal" = SOME d_equal_fn``),
 ("d_equal_pair_lk", ``lookup program "kl:buri.equal-pair" = SOME d_equal_pair``),
 ("d_equal_leaf_lk", ``lookup program "kl:buri.equal-leaf" = SOME d_equal_leaf``),
 ("d_eq_verdict_lk", ``lookup program "kl:buri.equality-verdict" = SOME d_eq_verdict``),
 ("d_fewer_lk", ``lookup program "kl:buri.fewer?" = SOME d_fewer``),
 ("d_apply_global_lk", ``lookup program "kl:buri.apply-global" = SOME d_apply_global``),
 ("d_apply_bound_lk", ``lookup program "kl:buri.apply-bound" = SOME d_apply_bound``),
 ("d_eval_thaw_lk", ``lookup program "kl:buri.eval-thaw" = SOME d_eval_thaw``),
 ("d_definition_lk", ``lookup program "kl:buri.definition" = SOME d_definition``),
 ("d_zip_lk", ``lookup program "kl:buri.zip" = SOME d_zip``),
 ("d_zip_h_lk", ``lookup program "kl:buri.zip-h" = SOME d_zip_h``),
 ("d_append_lk", ``lookup program "kl:buri.append" = SOME d_append``),
 ("ask_equal", ``!k a b r. ask k "kl:=" [a;b] = SOME r ==> r = Boolean (same a b)``),
 ("ask_assert", ``!k w u. ask k "kl:_scm.assert-boolean" [w] = SOME u ==>
    ?b. w = Boolean b /\ u = Boolean b``),
 ("ask_get", ``!k x env r. ask k "kl:buri.get" [Symbol x; enc_env env] = SOME r ==>
    r = case assoc x env of SOME v => L [Symbol "found"; enc v] | NONE => Symbol "missing"``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLambdaEvaluatorCapture.KLambdaEvaluatorCapture." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLambdaEvaluatorCapture.KLambdaEvaluatorCapture." goals;
val _ = export_theory();
