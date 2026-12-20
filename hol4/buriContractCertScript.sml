open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory pairTheory buriKLSyntaxTheory buriKLValueTheory;
val _ = new_theory "buriContractCert";
Datatype:
 rname = RVal | RUnbound | RLet | RIf | RType | RDefun | RDefunBad | RTrap | RApp | RApp0 | RCall | RCall0
 | RConseq | RExists | RFrame
 | AjSem | AjCtx | AjPartial | AjLam | AjFrozen 
End
Definition all_rnames_def:
 all_rnames = [RVal; RUnbound; RLet; RIf; RType; RDefun; RDefunBad; RTrap; RApp; RApp0; RCall; RCall0;
 RConseq; RExists; RFrame; AjSem; AjCtx; AjPartial; AjLam; AjFrozen]
End
Definition rname_text_def:
 rname_text r = case r of
 RVal => "r_val" | RUnbound => "r_unbound" | RLet => "r_let" | RIf => "r_if" | RType => "r_type"
 | RDefun => "r_defun" | RDefunBad => "r_defun_bad" | RTrap => "r_trap" | RApp => "r_app" | RApp0 => "r_app0"
 | RCall => "r_call" | RCall0 => "r_call0" | RConseq => "r_conseq" | RExists => "r_exists" | RFrame => "r_frame"
 | AjSem => "aj_sem" | AjCtx => "aj_ctx" | AjPartial => "aj_partial" | AjLam => "aj_lam" | AjFrozen => "aj_frozen"
End
Datatype:
 skel = SRule rname (skel list) | SHyp (num list) | SPrim (num list)
      | SRec (num list) | SSide (num list)
End
Datatype:
 cmode = CPartial | CTotal | CAlways
End
Type defn = “:((num list # (num list) list) # expr)”
Datatype:
 program = <| p_defs : defn list; p_main : expr |>
End
Datatype:
 cert = <| c_format : num list; c_theory : num list # int;
           c_program : num list # int; c_evaluator : num list # int;
           c_stmt : num list # cmode; c_hyps : (num list) list;
           c_measures : (num list # num list) list;
           c_bodies : (num list # skel) list; c_main : skel |>
End
Datatype:
 verdict = Accepted (num list # cmode) ((num list) list) ((num list) list) ((num list) list)
         | Rejected (num list)
End
Definition t_def:
 t s = of_string s
End
Definition decz_def:
 decz z = dec_text z
End
Definition lp_def:
 lp x = decz (&LENGTH x) ++ t ":" ++ x
End
Definition ser_def:
 (ser (ENum (NInt z)) = t "(n " ++ decz z ++ t ")") /\
 (ser (ENum (NFloat b)) = t "(f " ++ decz (&b) ++ t ")") /\
 (ser (EStr s) = t "(s " ++ lp s ++ t ")") /\
 (ser (ESym x) = t "(y " ++ lp x ++ t ")") /\
 (ser (EBool b) = if b then t "(b true)" else t "(b false)") /\
 (ser (ENil) = t "(nil)") /\
 (ser (EVar x) = t "(v " ++ lp x ++ t ")") /\
 (ser (ELam x b) = t "(lambda " ++ lp x ++ t " " ++ ser b ++ t ")") /\
 (ser (ELet x a b) = t "(let " ++ lp x ++ t " " ++ ser a ++ t " " ++ ser b ++ t ")") /\
 (ser (EIf c a b) = t "(if " ++ ser c ++ t " " ++ ser a ++ t " " ++ ser b ++ t ")") /\
 (ser (EAnd a b) = t "(and " ++ ser a ++ t " " ++ ser b ++ t ")") /\
 (ser (EOr a b) = t "(or " ++ ser a ++ t " " ++ ser b ++ t ")") /\
 (ser (ECond cs) = t "(cond" ++ ser_cs cs ++ t ")") /\
 (ser (ETrap a h) = t "(trap " ++ ser a ++ t " " ++ ser h ++ t ")") /\
 (ser (EFreeze a) = t "(freeze " ++ ser a ++ t ")") /\
 (ser (EType a) = t "(type " ++ ser a ++ t ")") /\
 (ser (EDefun f ps b) = t "(defun " ++ lp f ++ t " (" ++ FLAT (MAP (\p. lp p ++ t " ") ps) ++ t ") " ++ ser b ++ t ")") /\
 (ser (EApp h args) = t "(app " ++ ser h ++ ser_args args ++ t ")") /\
 (ser (ECall f args) = t "(call " ++ lp f ++ ser_args args ++ t ")") /\
 (ser_cs [] = []) /\
 (ser_cs ((c,b)::cs) = t " (" ++ ser c ++ t " " ++ ser b ++ t ")" ++ ser_cs cs) /\
 (ser_args [] = []) /\
 (ser_args (a::es) = t " " ++ ser a ++ ser_args es)
Termination
 WF_REL_TAC `measure (λz. case z of INL x => expr_size x | INR (INL y) => expr1_size y | INR (INR w) => expr3_size w)` >> simp [expr_size_def]
End
Definition ser_def_def:
 ser_def ((f,ps),b) = t "(def " ++ lp f ++ t " (" ++ FLAT (MAP (\p. lp p ++ t " ") ps) ++ t ") " ++ ser b ++ t ")"
End
Definition ser_program_def:
 ser_program p = t "(program" ++ FLAT (MAP (\d. t " " ++ ser_def d) p.p_defs) ++ t " (main " ++ ser p.p_main ++ t "))"
End
Definition hprime_def:
 hprime = (2305843009213693951:int)
End
Definition lh_go_def:
 (lh_go (h:int) [] = h) /\
 (lh_go h (c::cs) = lh_go ((h * 257 + (&c + 1)) % hprime) cs)
End
Definition lh_def:
 lh s = lh_go 7 s
End
Definition fingerprint_def:
 fingerprint p = lh (ser_program p)
End
Definition theory_name_def:
 theory_name = t "BURI/KL-CONTRACT-1"
End
Definition theory_text_def:
 theory_text = FLAT (MAP (\r. t (rname_text r) ++ t " ") all_rnames)
End
Definition pinned_theory_def:
 pinned_theory = (theory_name,lh theory_text)
End
Definition pinned_evaluator_def:
 pinned_evaluator = (t "e2e07_klambda",1927390069043521096:int)
End
Definition format_name_def:
 format_name = t "buri-contract-1"
End
Definition bodies_of_def:
 (bodies_of (ELam _ b) = b :: bodies_of b) /\
 (bodies_of (EFreeze b) = b :: bodies_of b) /\
 (bodies_of (ELet _ a b) = bodies_of a ++ bodies_of b) /\
 (bodies_of (EAnd a b) = bodies_of a ++ bodies_of b) /\
 (bodies_of (EOr a b) = bodies_of a ++ bodies_of b) /\
 (bodies_of (ETrap a b) = bodies_of a ++ bodies_of b) /\
 (bodies_of (EIf c a b) = bodies_of c ++ bodies_of a ++ bodies_of b) /\
 (bodies_of (EType a) = bodies_of a) /\
 (bodies_of (EDefun _ _ a) = bodies_of a) /\
 (bodies_of (ECond cs) = bodies_cs cs) /\
 (bodies_of (EApp h args) = bodies_of h ++ bodies_args args) /\
 (bodies_of (ECall _ args) = bodies_args args) /\
 (bodies_of (_) = []) /\
 (bodies_cs [] = []) /\
 (bodies_cs ((c,b)::cs) = bodies_of c ++ bodies_of b ++ bodies_cs cs) /\
 (bodies_args [] = []) /\
 (bodies_args (a::es) = bodies_of a ++ bodies_args es)
Termination
 WF_REL_TAC `measure (λz. case z of INL x => expr_size x | INR (INL y) => expr1_size y | INR (INR w) => expr3_size w)` >> simp [expr_size_def]
End
Definition closure_bodies_def:
 closure_bodies p = FLAT (MAP (\d. bodies_of (SND d)) p.p_defs) ++ bodies_of p.p_main
End
Definition atomic_def:
 atomic e = case e of ENum _ => T | EStr _ => T | ESym _ => T | EBool _ => T | ENil => T | EVar _ => T | ELam _ _ => T | EFreeze _ => T | _ => F
End
Definition fits_def:
 (fits bs (SRule r subs) e =
  case (r,subs,e) of
    (RVal,[],SOME x) => atomic x
  | (RUnbound,[],SOME (EVar _)) => T
  | (RLet,[d1;d2],SOME (ELet _ a b)) => fits bs d1 (SOME a) /\ fits bs d2 (SOME b)
  | (RIf,[d1;d2;d3],SOME (EIf x a b)) =>
      fits bs d1 (SOME x) /\ fits bs d2 (SOME a) /\ fits bs d3 (SOME b)
  | (RType,[d],SOME (EType a)) => fits bs d (SOME a)
  | (RDefun,[],SOME (EDefun _ _ _)) => T
  | (RDefunBad,[],SOME (EDefun _ _ _)) => T
  | (RTrap,[d1;d2;d3],SOME (ETrap a h)) =>
      fits bs d1 (SOME a) /\ fits bs d2 (SOME h) /\ fits bs d3 NONE
  | (RApp,d1::d2::ds,SOME (EApp h (a::args))) =>
      fits bs d1 (SOME h) /\ fits bs d2 NONE /\ fits_args bs ds (a::args)
  | (RApp0,[d1;d2],SOME (EApp h [])) => fits bs d1 (SOME h) /\ fits bs d2 NONE
  | (RCall,d1::ds,SOME (ECall _ (a::args))) => fits bs d1 NONE /\ fits_args bs ds (a::args)
  | (RCall0,[d1],SOME (ECall _ [])) => fits bs d1 NONE
  | (RConseq,[d],SOME x) => fits bs d (SOME x)
  | (RExists,[d],SOME x) => fits bs d (SOME x)
  | (RFrame,[d],SOME x) => fits bs d (SOME x)
  | (AjSem,[SSide _],NONE) => T
  | (AjCtx,k::sides,NONE) =>
      (case k of SHyp _ => T | SPrim _ => T | SRec _ => T | _ => F) /\
      EVERY (λx. case x of SSide _ => T | _ => F) sides
  | (AjPartial,[SSide _],NONE) => T
  | (AjLam,[d],NONE) => EXISTS (λb. fits bs d (SOME b)) bs
  | (AjFrozen,[d],NONE) => EXISTS (λb. fits bs d (SOME b)) bs
  | _ => F) /\
 (fits bs _ e = F) /\
 (fits_args bs [] [] = T) /\
 (fits_args bs (d::ds) (a::es) = (fits bs d (SOME a) /\ fits_args bs ds es)) /\
 (fits_args bs _ _ = F)
Termination
 WF_REL_TAC `measure (λz. case z of INL (bs,d,e) => skel_size d
                                 | INR (bs,ds,es) => skel1_size ds)` >>
 simp [fetch "-" "skel_size_def"] >> rw [] >> gvs [fetch "-" "skel_size_def"]
End
Definition leaves_def:
 (leaves (SRule _ subs) = leaves_list subs) /\
 (leaves x = [x]) /\
 (leaves_list [] = []) /\
 (leaves_list (d::ds) = leaves d ++ leaves_list ds)
Termination
 WF_REL_TAC `measure (λz. case z of INL d => skel_size d | INR ds => skel1_size ds)` >> simp [fetch "-" "skel_size_def"]
End
Definition hyps_used_def:
 hyps_used l = FLAT (MAP (λx. case x of SHyp h => [h] | _ => []) l)
End
Definition prims_used_def:
 prims_used l = FLAT (MAP (λx. case x of SPrim h => [h] | _ => []) l)
End
Definition recs_used_def:
 recs_used l = FLAT (MAP (λx. case x of SRec h => [h] | _ => []) l)
End
Definition sides_used_def:
 sides_used l = FLAT (MAP (λx. case x of SSide h => [h] | _ => []) l)
End
Definition memb_def:
 memb x l = EXISTS (text_eqb x) l
End
Definition dupb_def:
 (dupb [] = F) /\
 (dupb (x::xs) = (memb x xs \/ dupb xs))
End
Definition id_eqb_def:
 id_eqb (a:num list # int) b = (text_eqb (FST a) (FST b) /\ SND a = SND b)
End
Definition skel_of_def:
 (skel_of f [] = (NONE:skel option)) /\
 (skel_of f ((g,sk)::xs) = if text_eqb f g then SOME sk else skel_of f xs)
End
Definition prim_names_def:
 prim_names = MAP (λp. of_string (prim_name p)) all_prims
End
Definition def_names_def:
 def_names p = MAP (λd. FST (FST d)) p.p_defs
End
Definition all_skels_def:
 all_skels c = c.c_main::MAP SND c.c_bodies
End
Definition body_fits_def:
 body_fits bs c ((f,params:(num list) list),b) = case skel_of f c.c_bodies of SOME sk => fits bs sk (SOME b) | NONE => F
End
Definition check_def:
 check p c =
 let L = FLAT (MAP leaves (all_skels c)) in
 let bs = closure_bodies p in
 if ~(text_eqb (c.c_format) format_name) then Rejected (t "unknown-format")
 else if ~(id_eqb (c.c_theory) pinned_theory) then Rejected (t "stale-theory")
 else if ~(SND c.c_program = fingerprint p) then Rejected (t "stale-program")
 else if ~(id_eqb (c.c_evaluator) pinned_evaluator) then Rejected (t "stale-evaluator")
 else if dupb (c.c_hyps) then Rejected (t "duplicate-hypothesis")
 else if ~(EVERY (λh. memb h (c.c_hyps)) (hyps_used L)) then Rejected (t "undeclared-hypothesis")
 else if ~(EVERY (λh. memb h prim_names) (prims_used L)) then Rejected (t "unknown-primitive")
 else if ~(EVERY (λf. memb f (def_names p)) (recs_used L)) then Rejected (t "unknown-recursive-function")
 else if (case SND (c.c_stmt) of CTotal => ~(EVERY (λf. memb f (MAP FST (c.c_measures))) (recs_used L)) | _ => F )
   then Rejected (t "missing-measure")
 else if ~(EVERY (body_fits bs c) (p.p_defs)) then Rejected (t "body-shape")
 else if ~(fits bs (c.c_main) (SOME (p.p_main))) then Rejected (t "main-shape")
 else Accepted (c.c_stmt) (c.c_hyps) (prims_used L) (sides_used L)
End
Definition rule_shape_def:
 rule_shape r e = case r of
  RVal => atomic e = T
 | RUnbound => ?x. e = EVar x
 | RLet => ?x a b. e = ELet x a b
 | RIf => ?c a b. e = EIf c a b
 | RType => ?a. e = EType a
 | RDefun => ?f ps b. e = EDefun f ps b
 | RDefunBad => ?f ps b. e = EDefun f ps b
 | RTrap => ?a h. e = ETrap a h
 | RApp => ?h a args. e = EApp h (a :: args)
 | RApp0 => ?h. e = EApp h []
 | RCall => ?f a args. e = ECall f (a :: args)
 | RCall0 => ?f. e = ECall f []
 | RConseq => T | RExists => T | RFrame => T
 | AjSem => F | AjCtx => F | AjPartial => F | AjLam => F | AjFrozen => F
End
val goals = [
 ("all_rnames_complete", ``!r. MEM r all_rnames``),
 ("memb_In", ``!x l. memb x l = T ==> MEM x l``),
 ("check_identity", ``!p c st hs ps os. check p c = Accepted st hs ps os ==>
 c.c_format = format_name /\ c.c_theory = pinned_theory /\ SND (c.c_program) = fingerprint p /\
 c.c_evaluator = pinned_evaluator /\ st = c.c_stmt /\ hs = c.c_hyps``),
 ("check_ok", ``!p c st hs ps os. check p c = Accepted st hs ps os ==>
 let L = FLAT (MAP leaves (all_skels c)) in
 st = c.c_stmt /\ hs = c.c_hyps /\ ps = prims_used L /\ os = sides_used L /\
 dupb (c.c_hyps) = F /\
 EVERY (λh. memb h (c.c_hyps)) (hyps_used L) = T /\
 EVERY (λh. memb h prim_names) (prims_used L) = T /\
 EVERY (λf. memb f (def_names p)) (recs_used L) = T /\
 (SND (c.c_stmt) = CTotal ==> EVERY (λf. memb f (MAP FST (c.c_measures))) (recs_used L) = T) /\
 EVERY (body_fits (closure_bodies p) c) (p.p_defs) = T /\
 fits (closure_bodies p) (c.c_main) (SOME (p.p_main)) = T``),
 ("In_flat_map_leaf", ``!sel x L. MEM x (FLAT (MAP (sel:skel -> (num list) list) L)) ==> ?y. MEM y L /\ MEM x (sel y)``),
 ("check_hyps_declared", ``!p c st hs ps os. check p c = Accepted st hs ps os ==>
 !h. MEM (SHyp h) (FLAT (MAP leaves (all_skels c))) ==> MEM h hs``),
 ("check_hyps_distinct", ``!p c st hs ps os. check p c = Accepted st hs ps os ==> dupb hs = F``),
 ("check_prims_known", ``!p c st hs ps os. check p c = Accepted st hs ps os ==>
 !q. MEM (SPrim q) (FLAT (MAP leaves (all_skels c))) ==> MEM q prim_names``),
 ("check_recs_defined", ``!p c st hs ps os. check p c = Accepted st hs ps os ==>
 !f. MEM (SRec f) (FLAT (MAP leaves (all_skels c))) ==> MEM f (def_names p)``),
 ("check_total_measures", ``!p c st hs ps os. check p c = Accepted st hs ps os ==> SND st = CTotal ==>
 !f. MEM (SRec f) (FLAT (MAP leaves (all_skels c))) ==> MEM f (MAP FST (c.c_measures))``),
 ("check_shapes", ``!p c st hs ps os. check p c = Accepted st hs ps os ==>
 fits (closure_bodies p) (c.c_main) (SOME (p.p_main)) = T /\
 !f params b. MEM ((f,params),b) (p.p_defs) ==>
   ?sk. skel_of f (c.c_bodies) = SOME sk /\ fits (closure_bodies p) sk (SOME b) = T``),
 ("check_obligations", ``!p c st hs ps os. check p c = Accepted st hs ps os ==>
 os = sides_used (FLAT (MAP leaves (all_skels c))) /\ ps = prims_used (FLAT (MAP leaves (all_skels c)))``),
 ("stale_program_rejected", ``!p c. SND (c.c_program) <> fingerprint p ==>
 !st hs ps os. check p c <> Accepted st hs ps os``),
 ("stale_theory_rejected", ``!p c. c.c_theory <> pinned_theory ==>
 !st hs ps os. check p c <> Accepted st hs ps os``),
 ("stale_evaluator_rejected", ``!p c. c.c_evaluator <> pinned_evaluator ==>
 !st hs ps os. check p c <> Accepted st hs ps os``),
 ("fits_rule_shape", ``!bs r subs e. fits bs (SRule r subs) (SOME e) = T ==> rule_shape r e``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ContractCert.ContractCert." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ContractCert.ContractCert." goals;
val _ = export_theory();

