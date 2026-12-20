open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory relationTheory buriNativeTheory buriNativeRuntimeTheory;
val _ = new_theory "buriNativeSimulation";

Definition many_def:
 many fuel p rho es = eval_many (eval fuel p rho) es
End
Definition failure_def:
 failure r = case r of Raised _ _ => T | Unsupported => T | _ => F
End

val goals = [
 ("many_no_returned_failure", ``!fuel p rho es v.
   many fuel p rho es <> ArgumentFailure (Returned v)``),
 ("chain", ``!p a b c. reaches p a b ==> reaches p b c ==> reaches p a c``),
 ("one", ``!p a b. step p a = SOME b ==> reaches p a b``),
 ("eval_trace", ``!fuel p rho e v.
   eval fuel p rho e = Returned v ==> !k.
   reaches p (Enter rho e,k) (Deliver v,k)``),
 ("arguments_trace", ``!fuel p rho es vs name acc stack.
   many fuel p rho es = Values vs ==>
   reaches p (case es of
     [] => apply p name (REVERSE acc) stack
   | a::rest => (Enter rho a,Arguments rho name rest acc::stack))
   (apply p name (REVERSE acc ++ vs) stack)``),
 ("arguments_failure_trace", ``!fuel p rho.
   (!e r. eval fuel p rho e = r ==> failure r ==> !k.
     ?k'. reaches p (Enter rho e,k) (Fault r,k')) ==>
   !es r name acc stack.
   many fuel p rho es = ArgumentFailure r ==> failure r ==>
   ?k'. reaches p (case es of
     [] => apply p name (REVERSE acc) stack
   | a::rest => (Enter rho a,Arguments rho name rest acc::stack)) (Fault r,k')``),
 ("eval_failure_trace", ``!fuel p rho e r.
   eval fuel p rho e = r ==> failure r ==> !k.
   ?k'. reaches p (Enter rho e,k) (Fault r,k')``),
 ("step_execute", ``!p a b fuel r.
   transition p a b ==> execute fuel p b = r ==> execute (SUC fuel) p a = r``),
 ("trace_result", ``!p start finish r.
   reaches p start finish ==> execute 0 p finish = r ==>
   ?steps. execute steps p start = r``),
 ("eval_failure_execute", ``!fuel p rho e r.
   eval fuel p rho e = r ==> failure r ==>
   ?steps. execute steps p (Enter rho e,[]) = r``),
 ("trace_execute", ``!p start v.
   reaches p start (Deliver v,[]) ==> ?fuel. execute fuel p start = Returned v``),
 ("eval_execute", ``!fuel p rho e v.
   eval fuel p rho e = Returned v ==>
   ?steps. execute steps p (Enter rho e,[]) = Returned v``),
 ("run_invoke", ``!fuel ds name args v.
   run fuel ds name args = Returned v ==>
   ?steps. invoke steps ds name args = Returned v``),
 ("eval_concurrent", ``!fuel p rho e v wa wb observed.
   eval fuel p rho e = Returned v ==>
   concurrent_reaches p ((Enter rho e,[]),wa) ((Deliver observed,[]),wb) ==>
   observed = v``),
 ("eval_terminal_trace", ``!fuel p rho e r.
   eval fuel p rho e = r ==> r <> Exhausted ==> ?finish.
   reaches p (Enter rho e,[]) finish /\ step p finish = NONE /\ execute 0 p finish = r``),
 ("eval_result_execute", ``!fuel p rho e r.
   eval fuel p rho e = r ==> r <> Exhausted ==>
   ?steps. execute steps p (Enter rho e,[]) = r``),
 ("run_result_invoke", ``!fuel ds name args r.
   run fuel ds name args = r ==> r <> Exhausted ==>
   ?steps. invoke steps ds name args = r``),
 ("eval_concurrent_result", ``!fuel p rho e r wa wb finish.
   eval fuel p rho e = r ==> r <> Exhausted ==>
   concurrent_reaches p ((Enter rho e,[]),wa) (finish,wb) ==>
   step p finish = NONE ==> execute 0 p finish = r``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeSimulation.NativeSimulation." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeSimulation.NativeSimulation." goals;
val _ = export_theory();
