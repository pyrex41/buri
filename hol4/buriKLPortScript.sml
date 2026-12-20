open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory buriKLControlTheory;
val _ = new_theory "buriKLPort";

Datatype:
 port_rules = <| int_range : (int # int) option;
                 char_text : int -> (num list) option;
                 object_identity : bool;
                 arity_errors : bool;
                 defun_allowed : store -> num list -> bool;
                 time_kind_ok : num list -> bool;
                 unchecked_writes : bool;
                 resource_exn : resource -> kl_exn option;
                 port_prim : num list -> (num # (profile -> value list -> store -> presult)) option |>
End
Definition agreed_rules_def:
 agreed_rules = <| int_range := NONE;
                   char_text := (\z. if scalar_ok z then SOME [Num z] else NONE);
                   object_identity := F; arity_errors := F;
                   defun_allowed := (\s g. T); time_kind_ok := (\k. T);
                   unchecked_writes := F; resource_exn := (\r. NONE);
                   port_prim := (\g. NONE) |>
End
Definition in_range_def:
 in_range R z = case R.int_range of NONE => T | SOME (lo,hi) => lo <= z /\ z <= hi
End
Definition rule_arith_r_def:
 rule_arith_r R P p iop args s = case args of
   [VNum (NInt x); VNum (NInt y)] =>
     if in_range R (iop x y) then rule_arith P p iop args s else dom p
 | _ => rule_arith P p iop args s
End
(* As in num_div, only the exact nonzero-divisor quotient is inspected. *)
Definition rule_div_r_def:
 rule_div_r R P args s = case args of
   [VNum (NInt x); VNum (NInt y)] =>
     if y <> 0 /\ x % y = 0 /\ ~in_range R (x / y) then dom PDiv else rule_div P args s
 | _ => rule_div P args s
End
Definition rule_n_to_string_r_def:
 rule_n_to_string_r R args s = case args of
   [VNum (NInt z)] => (case R.char_text z of SOME t => ret (VStr t) s | NONE => dom PNToString)
 | _ => dom PNToString
End

Definition id_key_def:
 id_key = [0;105;100]:num list
End
Definition closure_id_def:
 closure_id rho = case rho of
   (k,VVec l)::_ => if text_eqb k id_key then SOME l else NONE
 | _ => NONE
End
Definition same_id_def:
 same_id r1 r2 = case (closure_id r1,closure_id r2) of
   (SOME x,SOME y) => SOME (x=y) | _ => NONE
End
Definition opaque_eq_def:
 opaque_eq a b = case (a,b) of
   (VLam _ _ r1,VLam _ _ r2) => same_id r1 r2
 | (VFrozen _ r1,VFrozen _ r2) => same_id r1 r2
 | (VLam _ _ _,VFrozen _ _) => SOME F
 | (VFrozen _ _,VLam _ _ _) => SOME F
 | _ => NONE
End
Definition eq_opaque_r_def:
 eq_opaque_r R a b = if R.object_identity then opaque_eq a b else NONE
End
Definition eq_go_r_def:
 (eq_go_r R pf h recvec (VNum x) (VNum y) = SOME (num_cmp pf PEqual x y)) /\
 (eq_go_r R pf h recvec (VSym x) (VSym y) = SOME (text_eqb x y)) /\
 (eq_go_r R pf h recvec (VStr x) (VStr y) = SOME (text_eqb x y)) /\
 (eq_go_r R pf h recvec (VBool x) (VBool y) = SOME (x=y)) /\
 (eq_go_r R pf h recvec VNil VNil = SOME T) /\
 (eq_go_r R pf h recvec (VCons a b) (VCons c d) =
   case eq_go_r R pf h recvec a c of SOME T => eq_go_r R pf h recvec b d | r => r) /\
 (eq_go_r R pf h recvec (VStream i) (VStream j) = SOME (i=j)) /\
 (eq_go_r R pf h recvec (VVec i) (VVec j) =
   if i=j then SOME T else if i < LENGTH h /\ j < LENGTH h
   then list_eq recvec (EL i h) (EL j h) else NONE) /\
 (eq_go_r R pf h recvec a b =
   if opaque_value a /\ opaque_value b then eq_opaque_r R a b else SOME F)
End
Definition eq_depth_r_def:
 (eq_depth_r R pf h 0 = (\a b. NONE)) /\
 (eq_depth_r R pf h (SUC d) = eq_go_r R pf h (eq_depth_r R pf h d))
End
Definition kl_eq_r_def:
 kl_eq_r R pf h a b = eq_depth_r R pf h (SUC (LENGTH h)) a b
End
Definition rule_equal_r_def:
 rule_equal_r R P args s = case args of
  [a;b] => (case kl_eq_r R P s.heap a b of SOME r => ret (VBool r) s | NONE => PDone (OWrong (kw "equality-undefined")))
 | _ => dom PEqual
End
Definition tagged_env_def:
 tagged_env (rho:((num list) # value) list) s = (id_key,VVec (LENGTH s.heap))::rho
End
Definition with_cell_def:
 with_cell s = s with heap := s.heap ++ [[]]
End
Definition rule_get_time_r_def:
 rule_get_time_r R P args s = case args of
   [VSym k] => if R.time_kind_ok k then rule_get_time P args s else dom PGetTime
 | _ => rule_get_time P args s
End
Definition rule_write_byte_r_def:
 rule_write_byte_r R args s =
   if R.unchecked_writes then
     (case args of
       [VNum (NInt b); VStream h] =>
         if 0 <= b /\ b < 256 then PIO (QWrite h [Num b]) (\r. ORet (VNum (NInt b)) s)
         else dom PWriteByte
     | _ => dom PWriteByte)
   else rule_write_byte args s
End
Definition prim_rule_r_def:
 prim_rule_r R P p args s = case p of
   PNToString => rule_n_to_string_r R args s
 | PEqual => rule_equal_r R P args s
 | PWriteByte => rule_write_byte_r R args s
 | PGetTime => rule_get_time_r R P args s
 | PAdd => rule_arith_r R P PAdd ($+) args s
 | PSub => rule_arith_r R P PSub ($-) args s
 | PMul => rule_arith_r R P PMul ($* ) args s
 | PDiv => rule_div_r R P args s
 | _ => prim_rule P p args s
End
Definition prim_move_r_def:
 prim_move_r R P p args rest k s =
   case prim_rule_r R P p args s of
      PDone out => MTau (pout_config P out rest k s)
    | PIO q kk => MIO q (\r. pout_config P (kk r) rest k s)
End
Definition arity_mismatch_def:
 arity_mismatch R (given:num) want = (R.arity_errors /\ given <> want)
End
Definition call_named_r_def:
 call_named_r R P g args k s =
   case lookup g s.gfuns of
      NONE => (case R.port_prim g of
         NONE => MTau <|ctl := Throw (XUndefinedFun g); kont := k; mem := s|>
       | SOME (n,rule) =>
           if arity_mismatch R (LENGTH args) n then MTau <|ctl := Throw XArity; kont := k; mem := s|>
           else if LENGTH args < n then MTau <|ctl := Ret (VPartial g args); kont := k; mem := s|>
           else (case rule P (FIRSTN n args) s of
               PDone out => MTau (pout_config P out (DROP n args) k s)
             | PIO q kk => MIO q (\r. pout_config P (kk r) (DROP n args) k s)))
    | SOME (FUser ps body) =>
        if arity_mismatch R (LENGTH args) (LENGTH ps) then MTau <|ctl := Throw XArity; kont := k; mem := s|>
        else if LENGTH args < LENGTH ps then MTau <|ctl := Ret (VPartial g args); kont := k; mem := s|>
        else MTau (continue_with P (DROP (LENGTH ps) args) k
                    (Eval (ZIP (ps,FIRSTN (LENGTH ps) args)) body) s)
    | SOME (FPrim p) =>
        if arity_mismatch R (LENGTH args) (prim_arity p) then MTau <|ctl := Throw XArity; kont := k; mem := s|>
        else if LENGTH args < prim_arity p then MTau <|ctl := Ret (VPartial g args); kont := k; mem := s|>
        else prim_move_r R P p (FIRSTN (prim_arity p) args) (DROP (prim_arity p) args) k s
End
Definition apply_value_r_def:
 apply_value_r R P f args k s =
   case (f,args) of
      (VFrozen body rho,[]) => MTau <|ctl := Eval rho body; kont := k; mem := s|>
    | (VLam x body rho,a::rest) => MTau (continue_with P rest k (Eval ((x,a)::rho) body) s)
    | (VPartial g prev,_) => call_named_r R P g (prev ++ args) k s
    | (VFrozen _ _,_::_) => MTau <|ctl := Throw XArity; kont := k; mem := s|>
    | (VLam _ _ _,[]) => MTau <|ctl := Throw XArity; kont := k; mem := s|>
    | (_,_) => MTau <|ctl := Throw XNotCallable; kont := k; mem := s|>
End
Definition eval_move_r_def:
 eval_move_r R P rho e k s = case e of
   ELam x b => if R.object_identity
     then MTau <|ctl := Ret (VLam x b (tagged_env rho s)); kont := k; mem := with_cell s|>
     else MTau <|ctl := Ret (VLam x b rho); kont := k; mem := s|>
 | EFreeze b => if R.object_identity
     then MTau <|ctl := Ret (VFrozen b (tagged_env rho s)); kont := k; mem := with_cell s|>
     else MTau <|ctl := Ret (VFrozen b rho); kont := k; mem := s|>
 | EDefun f ps b => if R.defun_allowed s f /\ nodupb ps
     then MTau <|ctl := Ret (VSym f); kont := k; mem := install_fun s f ps b|>
     else MTau <|ctl := Throw XBadDefinition; kont := k; mem := s|>
 | ECall f [] => call_named_r R P f [] k s
 | _ => eval_move P rho e k s
End
Definition ret_move_r_def:
 ret_move_r R P v f k s = case f of
   KHead [] rho => apply_value_r R P v [] k s
 | KArgs fv done [] rho => apply_value_r R P fv (REVERSE (v::done)) k s
 | KCallArgs g done [] rho => call_named_r R P g (REVERSE (v::done)) k s
 | KApply args => apply_value_r R P v args k s
 | _ => ret_move P v f k s
End
Definition next_r_def:
 next_r R P c = case c.ctl of
   Eval rho e => eval_move_r R P rho e c.kont c.mem
 | Ret v => (case c.kont of [] => MFinal (Normal v) | f::k => ret_move_r R P v f k c.mem)
 | Throw x => (case c.kont of [] => MFinal (Error x) | f::k => throw_move x f k c.mem)
 | Fail r => (case R.resource_exn r of
     SOME x => MTau <|ctl := Throw x; kont := c.kont; mem := c.mem|>
   | NONE => MFinal (ResourceOut r))
 | Halted (Signal sg) => MFinal (Killed sg)
 | Halted Cancel => MFinal Cancelled
 | Wrong w => MWrong w
End
Definition running_state_def:
 running_state c = case c.ctl of Eval _ _ => T | Ret _ => T | _ => F
End
Inductive step_r:
 (!R P c c'. next_r R P c = MTau c' ==> step_r R P c Tau c') /\
 (!R P c q kk r. next_r R P c = MIO q kk ==> step_r R P c (Obs (EvIO q r)) (kk r)) /\
 (!R P c r x. running_state c /\ R.resource_exn r = SOME x ==>
    step_r R P c Tau <|ctl := Throw x; kont := c.kont; mem := c.mem|>)
End

val goals = [
 ("eq_depth_r_agreed", ``!P h d a b.
    eq_depth_r agreed_rules P h d a b = eq_depth P h d a b``),
 ("kl_eq_r_agreed", ``!P h a b. kl_eq_r agreed_rules P h a b = kl_eq P h a b``),
 ("in_range_agreed", ``!z. in_range agreed_rules z = T``),
 ("rule_equal_agreed", ``!P args s. rule_equal_r agreed_rules P args s = rule_equal P args s``),
 ("rule_get_time_agreed", ``!P args s. rule_get_time_r agreed_rules P args s = rule_get_time P args s``),
 ("rule_arith_agreed", ``!P p iop args s. rule_arith_r agreed_rules P p iop args s = rule_arith P p iop args s``),
 ("rule_div_agreed", ``!P args s. rule_div_r agreed_rules P args s = rule_div P args s``),
 ("rule_n_to_string_agreed", ``!args s. rule_n_to_string_r agreed_rules args s = rule_n_to_string args s``),
 ("rule_write_byte_agreed", ``!args s. rule_write_byte_r agreed_rules args s = rule_write_byte args s``),
 ("prim_rule_r_agreed", ``!P p args s.
    prim_rule_r agreed_rules P p args s = prim_rule P p args s``),
 ("prim_move_r_agreed", ``!P p args rest k s.
    prim_move_r agreed_rules P p args rest k s = prim_move P p args rest k s``),
 ("call_named_r_agreed", ``!P g args k s.
    call_named_r agreed_rules P g args k s = call_named P g args k s``),
 ("apply_value_r_agreed", ``!P f args k s.
    apply_value_r agreed_rules P f args k s = apply_value P f args k s``),
 ("eval_move_r_agreed", ``!P rho e k s.
    eval_move_r agreed_rules P rho e k s = eval_move P rho e k s``),
 ("ret_move_r_agreed", ``!P v f k s.
    ret_move_r agreed_rules P v f k s = ret_move P v f k s``),
 ("next_r_agreed", ``!P c. next_r agreed_rules P c = next P c``),
 ("step_r_agreed", ``!P c l c'. step_r agreed_rules P c l c' <=> step P c l c'``),
 ("range_raises", ``!R P p iop x y s.
    in_range R (iop x y) = F ==>
    rule_arith_r R P p iop [VNum (NInt x); VNum (NInt y)] s = dom p``),
 ("no_partial_application", ``!R P g args k s ps b.
    R.arity_errors = T ==> lookup g s.gfuns = SOME (FUser ps b) ==>
    LENGTH args <> LENGTH ps ==>
    call_named_r R P g args k s = MTau <|ctl := Throw XArity; kont := k; mem := s|>``),
 ("defun_refused", ``!R P rho f ps b k s.
    R.defun_allowed s f = F ==>
    eval_move_r R P rho (EDefun f ps b) k s = MTau <|ctl := Throw XBadDefinition; kont := k; mem := s|>``),
 ("unchecked_write_returns", ``!R b h s r.
    R.unchecked_writes = T ==> (0 <= b /\ b < 256) ==>
    ?kk. rule_write_byte_r R [VNum (NInt b); VStream h] s = PIO (QWrite h [Num b]) kk /\
   kk r = ORet (VNum (NInt b)) s``),
 ("catchable_resource", ``!R P r x k s.
    R.resource_exn r = SOME x ==> next_r R P <|ctl := Fail r; kont := k; mem := s|> = MTau <|ctl := Throw x; kont := k; mem := s|>``),
 ("undefined_without_port_prim", ``!R P g args k s.
    lookup g s.gfuns = NONE ==> R.port_prim g = NONE ==>
    call_named_r R P g args k s = MTau <|ctl := Throw (XUndefinedFun g); kont := k; mem := s|>``),
 ("port_prim_called", ``!R P g n rule args k s out.
    lookup g s.gfuns = NONE ==> R.port_prim g = SOME (n, rule) ==> LENGTH args = n ==>
    rule P args s = PDone out ==>
    call_named_r R P g args k s = MTau (pout_config P out [] k s)``),
 ("closure_identity", ``!R P h x b r1 r2.
    R.object_identity = T ==>
    kl_eq_r R P h (VLam x b ((id_key, VVec 0) :: r1)) (VLam x b ((id_key, VVec 0) :: r1)) = SOME T /\
    kl_eq_r R P h (VLam x b ((id_key, VVec 0) :: r1)) (VLam x b ((id_key, VVec 1) :: r2)) = SOME F``),
 ("step_r_deterministic_tau", ``!R P c c1 c2.
    (!r. R.resource_exn r = NONE) ==>
    step_r R P c Tau c1 ==> step_r R P c Tau c2 ==> c1 = c2``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLPort.KLPort." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLPort.KLPort." goals;
val _ = export_theory();
