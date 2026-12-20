open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory buriKLControlTheory
     buriKLMetatheoryTheory;
val _ = new_theory "buriKLTail";

Definition loop_state_def:
 loop_state f x s k v =
   <|ctl := Eval [(x,v)] (ECall f [EVar x]); kont := k; mem := s|>
End

val goals = [
 ("tail_if", ``!P rho k s a b bv.
   next P <|ctl := Ret (VBool bv); kont := KIf a b rho::k; mem := s|> =
   MTau <|ctl := Eval rho (if bv then a else b); kont := k; mem := s|>``),
 ("tail_let", ``!P rho k s x b v.
   next P <|ctl := Ret v; kont := KLet x b rho::k; mem := s|> =
   MTau <|ctl := Eval ((x,v)::rho) b; kont := k; mem := s|>``),
 ("tail_cond", ``!P rho k s b rest.
   next P <|ctl := Ret (VBool T); kont := KCond b rest rho::k; mem := s|> =
   MTau <|ctl := Eval rho b; kont := k; mem := s|>``),
 ("tail_type", ``!P rho k s e.
   next P <|ctl := Eval rho (EType e); kont := k; mem := s|> =
   MTau <|ctl := Eval rho e; kont := k; mem := s|>``),
 ("tail_closure", ``!P k s x b env a.
   apply_value P (VLam x b env) [a] k s =
   MTau <|ctl := Eval ((x,a)::env) b; kont := k; mem := s|>``),
 ("tail_thaw", ``!P k s b env.
   apply_value P (VFrozen b env) [] k s =
   MTau <|ctl := Eval env b; kont := k; mem := s|>``),
 ("tail_named_call", ``!P k s g ps body args.
   lookup g s.gfuns = SOME (FUser ps body) ==> LENGTH args = LENGTH ps ==>
   call_named P g args k s =
   MTau <|ctl := Eval (ZIP (ps,args)) body; kont := k; mem := s|>``),
 ("tail_last_argument", ``!P rho k s g done v.
   next P <|ctl := Ret v; kont := KCallArgs g done [] rho::k; mem := s|> =
   call_named P g (REVERSE (v::done)) k s``),
 ("trap_body_not_tail", ``!P rho k s a h. P.stack_limit = NONE ==>
   next P <|ctl := Eval rho (ETrap a h); kont := k; mem := s|> =
   MTau <|ctl := Eval rho a; kont := KTrap h rho::k; mem := s|>``),
 ("and_second_not_tail", ``!P rho k s b. P.stack_limit = NONE ==>
   next P <|ctl := Ret (VBool T); kont := KAnd b rho::k; mem := s|> =
   MTau <|ctl := Eval rho b; kont := KAndR::k; mem := s|>``),
 ("stack_bound_enforced", ``!P n f k c s. P.stack_limit = SOME n ==> n <= LENGTH k ==>
   push P f k c s = <|ctl := Fail RStack; kont := k; mem := s|>``),
 ("push_room", ``!P s k.
   (case P.stack_limit of SOME n => LENGTH k < n | NONE => T) ==>
   !fr c. push P fr k c s = <|ctl := c; kont := fr::k; mem := s|>``),
 ("loop_cycle", ``!P f x s k.
   lookup f s.gfuns = SOME (FUser [x] (ECall f [EVar x])) ==>
   (case P.stack_limit of SOME n => LENGTH k < n | NONE => T) ==>
   !v. next P (loop_state f x s k v) =
     MTau <|ctl := Eval [(x,v)] (EVar x); kont := KCallArgs f [] [] [(x,v)]::k; mem := s|> /\
   next P <|ctl := Eval [(x,v)] (EVar x); kont := KCallArgs f [] [] [(x,v)]::k; mem := s|> =
     MTau <|ctl := Ret v; kont := KCallArgs f [] [] [(x,v)]::k; mem := s|> /\
   next P <|ctl := Ret v; kont := KCallArgs f [] [] [(x,v)]::k; mem := s|> =
     MTau (loop_state f x s k v)``),
 ("loop_silent_forever", ``!oracle pending tick P. (!w. pending w = NONE) ==>
   !f x s k. lookup f s.gfuns = SOME (FUser [x] (ECall f [EVar x])) ==>
   (case P.stack_limit of SOME n => LENGTH k < n | NONE => T) ==>
   !v w. silent_forever (cstep P oracle pending tick) (loop_state f x s k v,w)``),
 ("loop_diverges", ``!oracle pending tick P. (!w. pending w = NONE) ==>
   !f x s k. lookup f s.gfuns = SOME (FUser [x] (ECall f [EVar x])) ==>
   (case P.stack_limit of SOME n => LENGTH k < n | NONE => T) ==>
   !v w. behaves (cstep P oracle pending tick) (cfinal P)
     (loop_state f x s k v,w) (Diverges [])``),
 ("loop_bounded_continuation", ``!f x s k v.
   LENGTH (loop_state f x s k v).kont = LENGTH k /\
   LENGTH <|ctl := Ret v; kont := KCallArgs f [] [] [(x,v)]::k; mem := s|>.kont =
     SUC (LENGTH k)``)
];
val _ = List.app (fn (id,tm) => if type_of tm = bool andalso null (free_vars tm) then print ("BURI_GOAL KLTail.KLTail." ^ id ^ " UNKNOWN\n") else raise Fail id) goals;
val _ = buriTerm.emit "KLTail.KLTail." goals;
val _ = export_theory();
