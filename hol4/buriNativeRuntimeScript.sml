open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory relationTheory buriNativeTheory;
val _ = new_theory "buriNativeRuntime";

Datatype:
 control = Enter env expr | Deliver value | Fault result
End
Datatype:
 frame = Choose env expr expr | Bind env string expr
       | Conjoin env expr | Disjoin env expr
       | Arguments env string (expr list) (value list)
End
val _ = type_abbrev ("machine", ``:control # frame list``);

Definition apply_def:
 apply (p:program) name vs (stack:frame list) =
 case p name of
   SOME d => if LENGTH (params d) = LENGTH vs
             then (Enter (arguments (params d) vs) (body d),stack)
             else (Fault Unsupported,stack)
 | NONE => case external name vs of
             Returned v => (Deliver v,stack)
           | r => (Fault r,stack)
End
Definition step_def:
 step (p:program) (state:machine) =
 case state of
   (Enter rho (Lit v),k) => SOME (Deliver v,k)
 | (Enter rho (Var s),k) => SOME ((case rho s of SOME v => Deliver v | NONE => Fault Unsupported),k)
 | (Enter rho (If c a b),k) => SOME (Enter rho c,Choose rho a b::k)
 | (Enter rho (Let s a b),k) => SOME (Enter rho a,Bind rho s b::k)
 | (Enter rho (And a b),k) => SOME (Enter rho a,Conjoin rho b::k)
 | (Enter rho (Or a b),k) => SOME (Enter rho a,Disjoin rho b::k)
 | (Enter rho (Call s []),k) => SOME (apply p s [] k)
 | (Enter rho (Call s (a::args)),k) => SOME (Enter rho a,Arguments rho s args []::k)
 | (Deliver v,Choose rho a b::k) => SOME (Enter rho (case v of Boolean F => b | _ => a),k)
 | (Deliver v,Bind rho s b::k) => SOME (Enter (bind rho s v) b,k)
 | (Deliver v,Conjoin rho b::k) => SOME ((case v of Boolean F => Deliver (Boolean F) | _ => Enter rho b),k)
 | (Deliver v,Disjoin rho b::k) => SOME ((case v of Boolean F => Enter rho b | _ => Deliver v),k)
 | (Deliver v,Arguments rho s [] acc::k) => SOME (apply p s (REVERSE (v::acc)) k)
 | (Deliver v,Arguments rho s (a::args) acc::k) => SOME (Enter rho a,Arguments rho s args (v::acc)::k)
 | _ => NONE
End
Definition transition_def:
 transition p a b = (step p a = SOME b)
End
Definition reaches_def:
 reaches p = RTC (transition p)
End
Definition execute_def:
 execute fuel p m = case m of
   (Deliver v,[]) => Returned v
 | (Fault (Returned _),_) => Unsupported
 | (Fault r,_) => r
 | _ => case fuel of
          0 => Exhausted
        | SUC n => case step p m of SOME m' => execute n p m' | NONE => Unsupported
End
Definition invoke_def:
 invoke fuel ds name args = case lookup ds name of
   SOME d => if LENGTH (params d) = LENGTH args
             then execute fuel (lookup ds) (Enter (arguments (params d) args) (body d),[])
             else Unsupported
 | NONE => Unsupported
End

val _ = type_abbrev ("world", ``:string -> value option``);
Inductive interleaved:
 (* Local *) (!m m' (w:world). transition p m m' ==> interleaved p (m,w) (m',w)) /\
 (* Rebind *) (!m w w'. interleaved p (m,w) (m,w'))
End
Definition concurrent_reaches_def:
 concurrent_reaches p = RTC (interleaved p)
End

val goals = [
 ("execute_trace", ``!fuel p m v.
   execute fuel p m = Returned v ==> reaches p m (Deliver v,[])``),
 ("step_deterministic", ``!p a b c.
   transition p a b ==> transition p a c ==> b = c``),
 ("terminal_unique", ``!p a b. reaches p a b ==> !c.
   reaches p a c ==> step p b = NONE ==> step p c = NONE ==> b = c``),
 ("erase_rebindings", ``!p a b.
   concurrent_reaches p a b ==> reaches p (FST a) (FST b)``),
 ("concurrent_output_unique", ``!p start wa wb wc x y.
   concurrent_reaches p (start,wa) ((Deliver x,[]),wb) ==>
   concurrent_reaches p (start,wa) ((Deliver y,[]),wc) ==> x = y``),
 ("every_world_schedule_preserves_trace", ``!p start finish w w'.
   concurrent_reaches p (start,w) (finish,w') ==> reaches p start finish``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL NativeRuntime.NativeRuntime." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "NativeRuntime.NativeRuntime." goals;
val _ = export_theory();
