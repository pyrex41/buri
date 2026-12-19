open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory;
val _ = new_theory "buriKLControl";

(* Exact control machine from the Rocq KLSemantics module.  Primitive rules
   and source parsing are imported from their own theories. *)
Datatype:
 frame = KLet (num list) expr (((num list) # value) list)
       | KIf expr expr (((num list) # value) list)
       | KAnd expr (((num list) # value) list) | KAndR
       | KOr expr (((num list) # value) list) | KOrR
       | KCond expr ((expr # expr) list) (((num list) # value) list)
       | KTrap expr (((num list) # value) list)
       | KHead (expr list) (((num list) # value) list)
       | KArgs value (value list) (expr list) (((num list) # value) list)
       | KCallArgs (num list) (value list) (expr list) (((num list) # value) list)
       | KApply (value list)
End
Datatype:
 control = Eval (((num list) # value) list) expr | Ret value | Throw kl_exn
         | Fail resource | Halted env_event | Wrong (num list)
End
Datatype:
 config = <| ctl : control; kont : frame list; mem : store |>
End
Datatype:
 move = MTau config | MIO request (response -> config)
       | MFinal ((value,kl_exn) outcome) | MWrong (num list)
End

Definition push_def:
 push P f k c s =
   case P.stack_limit of NONE => <|ctl := c; kont := f::k; mem := s|>
   | SOME n => if n <= LENGTH k then <|ctl := Fail RStack; kont := k; mem := s|>
              else <|ctl := c; kont := f::k; mem := s|>
End
Definition continue_with_def:
 continue_with P rest k c s =
   case rest of [] => <|ctl := c; kont := k; mem := s|>
   | _ => push P (KApply rest) k c s
End
Definition pout_config_def:
 pout_config P out rest k s =
   case out of ORet v s' => continue_with P rest k (Ret v) s'
   | OThrow x => <|ctl := Throw x; kont := k; mem := s|>
   | OEval e => continue_with P rest k (Eval [] e) s
   | OFail r => <|ctl := Fail r; kont := k; mem := s|>
   | OWrong w => <|ctl := Wrong w; kont := k; mem := s|>
End
Definition prim_move_def:
 prim_move P p args rest k s =
   case prim_rule P p args s of
      PDone out => MTau (pout_config P out rest k s)
    | PIO q kk => MIO q (\r. pout_config P (kk r) rest k s)
End

Definition call_named_def:
 call_named P g args k s =
   case lookup g s.gfuns of
      NONE => MTau <|ctl := Throw (XUndefinedFun g); kont := k; mem := s|>
    | SOME (FUser ps body) =>
        if LENGTH args < LENGTH ps then MTau <|ctl := Ret (VPartial g args); kont := k; mem := s|>
        else MTau (continue_with P (DROP (LENGTH ps) args) k
                    (Eval (ZIP (ps,FIRSTN (LENGTH ps) args)) body) s)
    | SOME (FPrim p) =>
        if LENGTH args < prim_arity p then MTau <|ctl := Ret (VPartial g args); kont := k; mem := s|>
        else prim_move P p (FIRSTN (prim_arity p) args) (DROP (prim_arity p) args) k s
End

Definition apply_value_def:
 apply_value P f args k s =
   case (f,args) of
      (VFrozen body rho,[]) => MTau <|ctl := Eval rho body; kont := k; mem := s|>
    | (VLam x body rho,a::rest) => MTau (continue_with P rest k (Eval ((x,a)::rho) body) s)
    | (VPartial g prev,_) => call_named P g (prev ++ args) k s
    | (VFrozen _ _,_::_) => MTau <|ctl := Throw XArity; kont := k; mem := s|>
    | (VLam _ _ _,[]) => MTau <|ctl := Throw XArity; kont := k; mem := s|>
    | (_,_) => MTau <|ctl := Throw XNotCallable; kont := k; mem := s|>
End
Definition nodupb_def:
 (nodupb [] = T) /\
 (nodupb (x::xs) = ((~(bound xs x)) /\ nodupb xs))
End
Definition install_fun_def:
 install_fun s f ps b = <|heap := s.heap; gvals := s.gvals; gfuns := (f,FUser ps b)::s.gfuns|>
End

Definition eval_move_def:
 eval_move P rho e k s =
   case e of
      ENum n => MTau <|ctl := Ret (VNum n); kont := k; mem := s|>
    | EStr t => MTau <|ctl := Ret (VStr t); kont := k; mem := s|>
    | ESym x => MTau <|ctl := Ret (VSym x); kont := k; mem := s|>
    | EBool b => MTau <|ctl := Ret (VBool b); kont := k; mem := s|>
    | ENil => MTau <|ctl := Ret VNil; kont := k; mem := s|>
    | EVar x => MTau <|ctl := (case lookup x rho of SOME v => Ret v | NONE => Throw (XUnboundVar x)); kont := k; mem := s|>
    | ELam x b => MTau <|ctl := Ret (VLam x b rho); kont := k; mem := s|>
    | EFreeze b => MTau <|ctl := Ret (VFrozen b rho); kont := k; mem := s|>
    | ELet x a b => MTau (push P (KLet x b rho) k (Eval rho a) s)
    | EIf c a b => MTau (push P (KIf a b rho) k (Eval rho c) s)
    | EAnd a b => MTau (push P (KAnd b rho) k (Eval rho a) s)
    | EOr a b => MTau (push P (KOr b rho) k (Eval rho a) s)
    | ECond [] => MTau <|ctl := Throw XCondFail; kont := k; mem := s|>
    | ECond ((c,b)::rest) => MTau (push P (KCond b rest rho) k (Eval rho c) s)
    | ETrap a h => MTau (push P (KTrap h rho) k (Eval rho a) s)
    | EType a => MTau <|ctl := Eval rho a; kont := k; mem := s|>
    | EDefun f ps b => if nodupb ps then
         (MTau <|ctl := Ret (VSym f); kont := k; mem := install_fun s f ps b|>)
       else (MTau <|ctl := Throw XBadDefinition; kont := k; mem := s|>)
    | EApp h args => MTau (push P (KHead args rho) k (Eval rho h) s)
    | ECall f [] => call_named P f [] k s
    | ECall f (a::rest) => MTau (push P (KCallArgs f [] rest rho) k (Eval rho a) s)
End

Definition ret_move_def:
 ret_move P v f k s =
   case f of
      KLet x b rho => MTau <|ctl := Eval ((x,v)::rho) b; kont := k; mem := s|>
    | KIf a b rho => MTau <|ctl := (case v of VBool T => Eval rho a | VBool F => Eval rho b | _ => Throw XNotBoolean); kont := k; mem := s|>
    | KAnd b rho => (case v of VBool T => MTau (push P KAndR k (Eval rho b) s)
                    | VBool F => MTau <|ctl := Ret (VBool F); kont := k; mem := s|>
                    | _ => MTau <|ctl := Throw XNotBoolean; kont := k; mem := s|>)
    | KOr b rho => (case v of VBool T => MTau <|ctl := Ret (VBool T); kont := k; mem := s|>
                   | VBool F => MTau (push P KOrR k (Eval rho b) s)
                   | _ => MTau <|ctl := Throw XNotBoolean; kont := k; mem := s|>)
    | KAndR => MTau <|ctl := (case v of VBool b => Ret (VBool b) | _ => Throw XNotBoolean); kont := k; mem := s|>
    | KOrR => MTau <|ctl := (case v of VBool b => Ret (VBool b) | _ => Throw XNotBoolean); kont := k; mem := s|>
    | KCond b rest rho => MTau <|ctl := (case v of VBool T => Eval rho b | VBool F => Eval rho (ECond rest) | _ => Throw XNotBoolean); kont := k; mem := s|>
    | KTrap _ _ => MTau <|ctl := Ret v; kont := k; mem := s|>
    | KHead [] rho => apply_value P v [] k s
    | KHead (a::rest) rho => MTau <|ctl := Eval rho a; kont := KArgs v [] rest rho::k; mem := s|>
    | KArgs fv done [] rho => apply_value P fv (REVERSE (v::done)) k s
    | KArgs fv done (a::rest) rho => MTau <|ctl := Eval rho a; kont := KArgs fv (v::done) rest rho::k; mem := s|>
    | KCallArgs g done [] rho => call_named P g (REVERSE (v::done)) k s
    | KCallArgs g done (a::rest) rho => MTau <|ctl := Eval rho a; kont := KCallArgs g (v::done) rest rho::k; mem := s|>
    | KApply args => apply_value P v args k s
End

Definition throw_move_def:
 throw_move x f k s = case f of
    KTrap h rho => MTau <|ctl := Eval rho h; kont := KApply [VExn x]::k; mem := s|>
  | _ => MTau <|ctl := Throw x; kont := k; mem := s|>
End
Definition next_def:
 next P c = case c.ctl of
   Eval rho e => eval_move P rho e c.kont c.mem
 | Ret v => (case c.kont of [] => MFinal (Normal v) | f::k => ret_move P v f k c.mem)
 | Throw x => (case c.kont of [] => MFinal (Error x) | f::k => throw_move x f k c.mem)
 | Fail r => MFinal (ResourceOut r)
 | Halted (Signal sg) => MFinal (Killed sg)
 | Halted Cancel => MFinal Cancelled
 | Wrong w => MWrong w
End
Inductive step:
 (!P c c'. next P c = MTau c' ==> step P c Tau c') /\
 (!P c q kk r. next P c = MIO q kk ==> step P c (Obs (EvIO q r)) (kk r))
End
Definition final_def:
 final P c out = (next P c = MFinal out)
End
Definition wrong_def:
 wrong P c = ?w. next P c = MWrong w
End

val _ = export_theory();
