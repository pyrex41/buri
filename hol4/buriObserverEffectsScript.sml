open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     optionTheory stringTheory buriNativeTheory buriObserverInputTheory;
val _ = new_theory "buriObserverEffects";

Datatype:
 event = Frontend value result | Arity value value | Compile value result
       | Activate value result | ReadRecords | WriteRecords value
       | WriteFile value value result | ReadFile value value
End
Datatype:
 outcome = Out result value (event list)
End
Definition answer_def:
 answer (Out r st es) = r
End
Definition records_def:
 records (Out r st es) = st
End
Definition trace_def:
 trace (Out r st es) = es
End
val _ = type_abbrev ("computation", ``:value -> outcome``);
Definition return_result_def:
 return_result r st = Out r st []
End
Definition ret_def:
 ret v = return_result (Returned v)
End
Definition bind_def:
 bind (m:computation) (k:value -> computation) st =
   let res = m st in
   case answer res of
     Returned v => (let next = k v (records res) in
       Out (answer next) (records next) (trace res ++ trace next))
   | _ => res
End
Definition effect_def:
 effect r st es = Out r st es
End
Definition dispatch_def:
 dispatch compiler activate name vs st =
   case (name,vs) of
     ("kl:length",[xs]) => (case elements xs of
       SOME ys => Out (Returned (Integer (&(LENGTH ys)))) st []
     | NONE => Out Unsupported st [])
   | ("kl:shen.store-arity",[s;arityVal]) => Out (Returned s) st [Arity s arityVal]
   | ("kl:_scm.kl->scheme",[src]) => Out (compiler src) st [Compile src (compiler src)]
   | ("eval",[tgt]) => Out (activate tgt) st [Activate tgt (activate tgt)]
   | ("kl:value",[Symbol "buri.observed"]) => Out (Returned st) st [ReadRecords]
   | ("kl:set",[Symbol "buri.observed";v]) => Out (Returned v) v [WriteRecords v]
   | ("begin",_) => Out (Returned (if vs = [] then Nil else LAST vs)) st []
   | _ => Out (external name vs) st []
End

(* The local argument traversal threads both state and the continuation. *)
Definition many_def:
 (many run [] k = k []) /\
 (many run (a::rest) k =
   bind (run a) (\v. many run rest (\vs. k (v::vs))))
End
Definition eval_with_step_def:
 eval_with_step f (p:program) operation (rho:env) e =
   let run = f p operation in
   case e of
     Lit v => ret v
   | Var s => (case rho s of SOME v => ret v | NONE => return_result Unsupported)
   | If c a b => bind (run rho c) (\v. run rho (if v = Boolean F then b else a))
   | Let s a b => bind (run rho a) (\v. run (buriNative$bind rho s v) b)
   | And a b => bind (run rho a) (\v. if v = Boolean F then ret v else run rho b)
   | Or a b => bind (run rho a) (\v. if v = Boolean F then run rho b else ret v)
   | Call s es => many (run rho) es (\vs.
       case p s of
         SOME d => if LENGTH (params d) = LENGTH vs
                   then run (arguments (params d) vs) (body d)
                   else return_result Unsupported
       | NONE => operation s vs)
End
Definition eval_with_def:
 (eval_with 0 = (\p operation rho e. return_result Exhausted)) /\
 (eval_with (SUC n) = eval_with_step (eval_with n))
End
Definition eval_def:
 eval fuel p compiler activate = eval_with fuel p (dispatch compiler activate)
End
Definition invoke_def:
 invoke fuel compiler activate name args =
   case lookup observer_program name of
     SOME d => if LENGTH (params d) = LENGTH args
               then eval fuel (lookup observer_program) compiler activate
                      (arguments (params d) args) (body d)
               else return_result Unsupported
   | NONE => return_result Unsupported
End
Definition form_def:
 form name args b = L [Symbol "defun";name;L args;b]
End
Definition prefix_def:
 prefix name (args:value list) = [Arity name (Integer (&(LENGTH args)))]
End
Definition failed_def:
 failed r = case r of Returned _ => F | _ => T
End

val goals = [
 ("elements_list", ``!xs. elements (L xs) = SOME xs``),
 ("captured_install_success", ``!compiler activate name args b target result previous.
 compiler (form (Symbol name) args b) = Returned target ==>
 activate target = Returned result ==>
 invoke 30 compiler activate "kl:buri.install-observed" [form (Symbol name) args b] previous =
 Out (Returned (Symbol name))
   (Pair (L [form (Symbol name) args b;target]) previous)
   (prefix (Symbol name) args ++
    [Compile (form (Symbol name) args b) (Returned target);
     Activate target (Returned result);ReadRecords;
     WriteRecords (Pair (L [form (Symbol name) args b;target]) previous)])``),
 ("captured_compile_failure", ``!compiler activate name args b failure previous.
 compiler (form (Symbol name) args b) = failure ==> failed failure ==>
 invoke 30 compiler activate "kl:buri.install-observed" [form (Symbol name) args b] previous =
 Out failure previous (prefix (Symbol name) args ++ [Compile (form (Symbol name) args b) failure])``),
 ("captured_activation_failure", ``!compiler activate name args b target failure previous.
 compiler (form (Symbol name) args b) = Returned target ==>
 activate target = failure ==> failed failure ==>
 invoke 30 compiler activate "kl:buri.install-observed" [form (Symbol name) args b] previous =
 Out failure previous (prefix (Symbol name) args ++
 [Compile (form (Symbol name) args b) (Returned target);Activate target failure])``),
 ("published_target_was_activated", ``!compiler activate name args b target result previous.
 compiler (form (Symbol name) args b) = Returned target ==>
 activate target = Returned result ==>
 trace (invoke 30 compiler activate "kl:buri.install-observed" [form (Symbol name) args b] previous) =
 [Arity (Symbol name) (Integer (&(LENGTH args)));
 Compile (form (Symbol name) args b) (Returned target);Activate target (Returned result);
 ReadRecords;WriteRecords (Pair (L [form (Symbol name) args b;target]) previous)]``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ObserverEffects.ObserverEffects." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ObserverEffects.ObserverEffects." goals;
val _ = export_theory();
