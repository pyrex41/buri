open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLControlTheory buriJitKTermTheory;
val _ = new_theory "buriJitKTermFv";
val _ = numLib.prefer_num();

Definition fv_scope_def:
 fv_scope g rho0 rho e <=>
   !y. MEM y (fv e) ==> MEM y g \/ (lookup y rho0 = NONE /\ lookup y rho = NONE)
End

Definition fund_at_def:
 fund_at sealed D k <=>
 !w g rho0 rho e. wf_world w ==> EnvRel_with (VRel sealed D k) w g rho0 rho ==>
   fv_scope g rho0 rho e ==> ERel sealed D k w rho0 e rho e
End

val goals = [
 ("expr_ind'", ``!Q : expr -> bool.
    (!n. Q (ENum n)) ==>
    (!t. Q (EStr t)) ==>
    (!s. Q (ESym s)) ==>
    (!b. Q (EBool b)) ==>
    Q ENil ==>
    (!x. Q (EVar x)) ==>
    (!x b. Q b ==> Q (ELam x b)) ==>
    (!x a b. Q a ==> Q b ==> Q (ELet x a b)) ==>
    (!c a b. Q c ==> Q a ==> Q b ==> Q (EIf c a b)) ==>
    (!a b. Q a ==> Q b ==> Q (EAnd a b)) ==>
    (!a b. Q a ==> Q b ==> Q (EOr a b)) ==>
    (!cl. EVERY (\p. Q (FST p) /\ Q (SND p)) cl ==> Q (ECond cl)) ==>
    (!a b. Q a ==> Q b ==> Q (ETrap a b)) ==>
    (!b. Q b ==> Q (EFreeze b)) ==>
    (!b. Q b ==> Q (EType b)) ==>
    (!f ps b. Q b ==> Q (EDefun f ps b)) ==>
    (!h args. Q h ==> EVERY Q args ==> Q (EApp h args)) ==>
    (!f args. EVERY Q args ==> Q (ECall f args)) ==>
    !e. Q e``),
 ("fv_cond", ``!cl. fv (ECond cl) = FLAT (MAP (\p. fv (FST p) ++ fv (SND p)) cl)``),
 ("fv_call", ``!f args. fv (ECall f args) = FLAT (MAP fv args)``),
 ("fv_app", ``!h args. fv (EApp h args) = fv h ++ FLAT (MAP fv args)``),
 ("scoped_cond", ``!g cl. scoped g (ECond cl) = EVERY (\p. scoped g (FST p) /\ scoped g (SND p)) cl``),
 ("bound_In", “!g x. bound g x ==> MEM x g”),
 ("In_filter_neq", “!x y l. MEM y (FILTER (\z. ~buriKLSyntax$text_eqb z x) l) <=> MEM y l /\ y <> x”),
 ("scoped_fv", “!g e. scoped g e ==> !x. MEM x (fv e) ==> MEM x g”),
 ("fv_lam_iff", “!x b y. MEM y (fv (ELam x b)) <=> MEM y (fv b) /\ y <> x”),
 ("fv_let_iff", ``!x a b y. MEM y (fv (ELet x a b)) <=>
    MEM y (fv a) \/ (MEM y (fv b) /\ y <> x)``),
 ("fv_defun", ``!f ps b. fv (EDefun f ps b) = []``),
 ("scoped_defun_fv", ``!g f ps b. scoped g (EDefun f ps b) = T ==>
    !y. MEM y (fv b) ==> MEM y ps``),
 ("fv_cond_iff", ``!cl y. MEM y (fv (ECond cl)) <=>
    ?c b. MEM (c,b) cl /\ (MEM y (fv c) \/ MEM y (fv b))``),
 ("fv_call_iff", ``!f args y. MEM y (fv (ECall f args)) <=> (?a. MEM a args /\ MEM y (fv a))``),
 ("fv_app_iff", ``!h args y. MEM y (fv (EApp h args)) <=> MEM y (fv h) \/ (?a. MEM a args /\ MEM y (fv a))``),
 ("fv_scope_of_scoped", ``!g (rho0:(num list # 'a) list) (rho:(num list # 'b) list) e.
    scoped g e = T ==> fv_scope g rho0 rho e``),
 ("fv_scope_sub", ``!g (rho0:(num list # 'a) list) (rho:(num list # 'b) list) e e'.
    (!y. MEM y (fv e') ==> MEM y (fv e)) ==> fv_scope g rho0 rho e ==> fv_scope g rho0 rho e'``),
 ("fv_scope_bind", ``!g (rho0:(num list # 'a) list) (rho:(num list # 'b) list) x b v0 v.
   (!y. MEM y (fv b) ==> y <> x ==> fv_scope g rho0 rho (EVar y)) ==>
   fv_scope (x::g) ((x,v0)::rho0) ((x,v)::rho) b``),
 ("fv_scope_lam_body", ``!g (rho0:(num list # 'a) list) (rho:(num list # 'b) list) x b v0 v.
   fv_scope g rho0 rho (ELam x b) ==>
   fv_scope (x::g) ((x,v0)::rho0) ((x,v)::rho) b``),
 ("fv_scope_let_bound", ``!g (rho0:(num list # 'a) list) (rho:(num list # 'b) list) x a b.
   fv_scope g rho0 rho (ELet x a b) ==> fv_scope g rho0 rho a``),
 ("fv_scope_let_body", ``!g (rho0:(num list # 'a) list) (rho:(num list # 'b) list) x a b v0 v.
   fv_scope g rho0 rho (ELet x a b) ==>
   fv_scope (x::g) ((x,v0)::rho0) ((x,v)::rho) b``),
 ("fv_scope_if",
  ``!g (rho0 : (num list # 'a) list) (rho : (num list # 'b) list) c a b.
      fv_scope g rho0 rho (EIf c a b) ==>
      fv_scope g rho0 rho c /\ fv_scope g rho0 rho a /\ fv_scope g rho0 rho b``),
 ("fv_scope_pair",
  ``!g (rho0 : (num list # 'a) list) (rho : (num list # 'b) list) a b e.
      (!y. MEM y (fv e) <=> MEM y (fv a) \/ MEM y (fv b)) ==>
      fv_scope g rho0 rho e ==>
      fv_scope g rho0 rho a /\ fv_scope g rho0 rho b``),
 ("fv_scope_and",
  ``!g (rho0 : (num list # 'a) list) (rho : (num list # 'b) list) a b.
      fv_scope g rho0 rho (EAnd a b) ==>
      fv_scope g rho0 rho a /\ fv_scope g rho0 rho b``),
 ("fv_scope_or",
  ``!g (rho0 : (num list # 'a) list) (rho : (num list # 'b) list) a b.
      fv_scope g rho0 rho (EOr a b) ==>
      fv_scope g rho0 rho a /\ fv_scope g rho0 rho b``),
 ("fv_scope_trap", “!g rho0 rho a b.
   fv_scope g rho0 rho (ETrap a b) ==>
   fv_scope g rho0 rho a /\ fv_scope g rho0 rho b”),
 ("fv_scope_freeze", “!g rho0 rho b.
   fv_scope g rho0 rho (EFreeze b) ==> fv_scope g rho0 rho b”),
 ("fv_scope_type", “!g rho0 rho b.
   fv_scope g rho0 rho (EType b) ==> fv_scope g rho0 rho b”),
 ("fv_scope_cond", “!g rho0 rho cl.
   fv_scope g rho0 rho (ECond cl) ==>
   EVERY (\p. fv_scope g rho0 rho (FST p) /\ fv_scope g rho0 rho (SND p)) cl”),
 ("fv_scope_app",
  ``!g (rho0 : (num list # 'a) list) (rho : (num list # 'b) list) h args.
      fv_scope g rho0 rho (EApp h args) ==>
      fv_scope g rho0 rho h /\ EVERY (fv_scope g rho0 rho) args``),
 ("fv_scope_call",
  ``!g (rho0 : (num list # 'a) list) (rho : (num list # 'b) list) f args.
      fv_scope g rho0 rho (ECall f args) ==>
      EVERY (fv_scope g rho0 rho) args``),
 ("fv_scope_defun",
  ``!g (rho0 : (num list # 'a) list) (rho : (num list # 'b) list) f ps b.
      fv_scope g rho0 rho (EDefun f ps b)``),
 ("fund_below_0", ``!sealed D. fund_below sealed D 0``),
 ("fund_below_S",
  ``!sealed D k. fund_below sealed D k ==> fund_at sealed D k ==>
                  fund_below sealed D (SUC k)``),
 ("fund_below_at",
  ``!sealed D k. fund_below sealed D (SUC k) ==> fund_at sealed D k``),
 ("fund_below_all",
  ``!sealed D. (!k. fund_below sealed D k ==> fund_at sealed D k) ==>
               !k. fund_below sealed D k``),
 ("fund_gen_of_step",
  ``!sealed D. (D_wf sealed D ==> !k. fund_below sealed D k ==> fund_at sealed D k) ==>
               fund_gen_statement sealed D``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if String.isPrefix "fv_scope_" id then 2 else 0)
 then print ("BURI_GOAL JitKTermFv.JitKTermFv." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitKTermFv.JitKTermFv." goals;
val _ = export_theory();
