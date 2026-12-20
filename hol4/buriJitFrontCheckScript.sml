open HolKernel Parse boolLib bossLib arithmeticTheory listTheory pairTheory
     optionTheory stringTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerStepTheory buriJitKRefTheory buriJitKRefBaseTheory;
val _ = new_theory "buriJitFrontCheck";
val _ = numLib.prefer_num();

Definition num_eqb_def:
 (num_eqb (NInt x) (NInt y) = (x = y)) /\
 (num_eqb (NFloat x) (NFloat y) = (x = y)) /\
 (num_eqb _ _ = F)
End

Definition forall2b_def:
 (forall2b (f:'a -> 'b -> bool) [] [] = T) /\
 (forall2b f (x::xs) (y::ys) = (f x y /\ forall2b f xs ys)) /\
 (forall2b f _ _ = F)
End

Definition expr_eqb_def:
 (expr_eqb (ENum x) rhs = (case rhs of (ENum y) => num_eqb x y | _ => F)) /\
 (expr_eqb (EStr x) rhs = (case rhs of (EStr y) => buriKLSyntax$text_eqb x y | _ => F)) /\
 (expr_eqb (ESym x) rhs = (case rhs of (ESym y) => buriKLSyntax$text_eqb x y | _ => F)) /\
 (expr_eqb (EBool x) rhs = (case rhs of (EBool y) => (x = y) | _ => F)) /\
 (expr_eqb ENil rhs = (case rhs of ENil => T | _ => F)) /\
 (expr_eqb (EVar x) rhs = (case rhs of (EVar y) => buriKLSyntax$text_eqb x y | _ => F)) /\
 (expr_eqb (ELam x a) rhs = (case rhs of (ELam y b) => (buriKLSyntax$text_eqb x y /\ expr_eqb a b) | _ => F)) /\
 (expr_eqb (ELet x a c) rhs = (case rhs of (ELet y b d) => (buriKLSyntax$text_eqb x y /\ expr_eqb a b /\ expr_eqb c d) | _ => F)) /\
 (expr_eqb (EIf x a c) rhs = (case rhs of (EIf y b d) => (expr_eqb x y /\ expr_eqb a b /\ expr_eqb c d) | _ => F)) /\
 (expr_eqb (EAnd a c) rhs = (case rhs of (EAnd b d) => (expr_eqb a b /\ expr_eqb c d) | _ => F)) /\
 (expr_eqb (EOr a c) rhs = (case rhs of (EOr b d) => (expr_eqb a b /\ expr_eqb c d) | _ => F)) /\
 (expr_eqb (ETrap a c) rhs = (case rhs of (ETrap b d) => (expr_eqb a b /\ expr_eqb c d) | _ => F)) /\
 (expr_eqb (ECond xs) rhs = (case rhs of (ECond ys) => expr_eqb_cl xs ys | _ => F)) /\
 (expr_eqb (EFreeze a) rhs = (case rhs of (EFreeze b) => expr_eqb a b | _ => F)) /\
 (expr_eqb (EType a) rhs = (case rhs of (EType b) => expr_eqb a b | _ => F)) /\
 (expr_eqb (EDefun f ps a) rhs = (case rhs of (EDefun g qs b) => (buriKLSyntax$text_eqb f g /\ forall2b buriKLSyntax$text_eqb ps qs /\ expr_eqb a b) | _ => F)) /\
 (expr_eqb (EApp a xs) rhs = (case rhs of (EApp b ys) => (expr_eqb a b /\ expr_eqb_es xs ys) | _ => F)) /\
 (expr_eqb (ECall f xs) rhs = (case rhs of (ECall g ys) => (buriKLSyntax$text_eqb f g /\ expr_eqb_es xs ys) | _ => F)) /\
 (expr_eqb_cl [] [] = T) /\
 (expr_eqb_cl ((a,c)::xs) ((b,d)::ys) =
   (expr_eqb a b /\ expr_eqb c d /\ expr_eqb_cl xs ys)) /\
 (expr_eqb_cl _ _ = F) /\
 (expr_eqb_es [] [] = T) /\
 (expr_eqb_es (a::xs) (b::ys) = (expr_eqb a b /\ expr_eqb_es xs ys)) /\
 (expr_eqb_es _ _ = F)
Termination
 WF_REL_TAC `measure (\z. case z of INL (e,r) => expr_size e
   | INR (INL (cs,r)) => expr1_size cs | INR (INR (es,r)) => expr3_size es)` >>
 simp [expr_size_def]
End

Type rule = “:((num list) list -> expr -> expr -> bool) -> (num list) list -> expr -> expr -> bool”

Definition same_def:
 same check g e0 e <=>
   case (e0,e) of
     (ELam x0 b0,ELam x b) => text_eqb x0 x /\ check (x::g) b0 b
   | (ELet x0 a0 b0,ELet x a b) => text_eqb x0 x /\ check g a0 a /\ check (x::g) b0 b
   | (EIf c0 a0 b0,EIf c a b) => check g c0 c /\ check g a0 a /\ check g b0 b
   | (EAnd a0 b0,EAnd a b) => check g a0 a /\ check g b0 b
   | (EOr a0 b0,EOr a b) => check g a0 a /\ check g b0 b
   | (ETrap a0 b0,ETrap a b) => check g a0 a /\ check g b0 b
   | (ECond l0,ECond l) =>
       forall2b (\p0 p. check g (FST p0) (FST p) /\ check g (SND p0) (SND p)) l0 l
   | (EFreeze b0,EFreeze b) => check g b0 b
   | (EType b0,EType b) => check g b0 b
   | (EApp h0 l0,EApp h l) => check g h0 h /\ forall2b (check g) l0 l
   | (ECall f0 l0,ECall f l) => text_eqb f0 f /\ forall2b (check g) l0 l
   | _ => F
End

Definition fchk_def:
 (fchk (rules:rule list) 0 = (\g e0 e. F)) /\
 (fchk rules (SUC f) = (\g e0 e.
   (expr_eqb e0 e /\ scoped g e) \/ same (fchk rules f) g e0 e \/
   EXISTS (\r. r (fchk rules f) g e0 e) rules))
End

Definition ERel_anti_statement_def:
 ERel_anti_statement sealed D <=>
   !k w rho0 e0 rho e.
    (!j w' k0 s0 s. j <= k ==> wext w w' ==> SRel sealed D j w' s0 s ==>
       ?rho0' e0' s0'.
         srun sealed <|ctl := Eval rho0 e0; kont := k0; mem := s0|> []
                     <|ctl := Eval rho0' e0'; kont := k0; mem := s0'|> /\
         SRel sealed D j w' s0' s /\ ERel sealed D j w' rho0' e0' rho e) ==>
    ERel sealed D k w rho0 e0 rho e
End

Definition FrontHyps_def:
 FrontHyps sealed D <=>
   D_wf sealed D /\ KRef_refl_statement sealed D /\ KRef_scope_statement sealed D /\
   ERel_anti_statement sealed D /\
   compat_lit_statement sealed D /\ compat_var_statement sealed D /\
   compat_let_statement sealed D /\ compat_if_statement sealed D /\
   compat_and_statement sealed D /\ compat_or_statement sealed D /\
   compat_cond_statement sealed D /\ compat_type_statement sealed D /\
   compat_trap_statement sealed D /\ compat_lambda_statement sealed D /\
   compat_freeze_statement sealed D /\ compat_call_statement sealed D /\
   compat_app_statement sealed D /\ compat_defun_statement sealed D
End

Definition chk_sound_def:
 chk_sound sealed D c <=> !g a b. c g a b ==> KRef sealed D g a b
End

Definition rule_sound_def:
 rule_sound sealed D (r:rule) <=>
   !check. chk_sound sealed D check ==> !g e0 e. r check g e0 e ==> KRef sealed D g e0 e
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
 ("num_eqb_eq", “!a b. num_eqb a b = T ==> a = b”),
 ("forall2b_sound", “!(f:'a -> 'b -> bool) (Q:'a -> 'b -> bool) l0 l.
    (!a b. MEM a l0 ==> f a b = T ==> Q a b) ==>
    forall2b f l0 l = T ==> LIST_REL Q l0 l”),
 ("text_list_eq", “!ps qs. forall2b buriKLSyntax$text_eqb ps qs = T ==> ps = qs”),
 ("expr_eqb_eq", “!a b. expr_eqb a b = T ==> a = b”),
 ("fchk_rejects_unscoped", “!n. fchk [] n [] (EVar (of_string "x")) (EVar (of_string "x")) = F”),
 ("front_scope_proved", “!sealed D. KRef_scope_statement sealed D”),
 ("front_anti_proved", “!sealed D. ERel_anti_statement sealed D”),
 ("same_sound", “!sealed D. FrontHyps sealed D ==>
    !check. chk_sound sealed D check ==> !g e0 e.
    same check g e0 e = T ==> KRef sealed D g e0 e”),
 ("fchk_sound", “!sealed D. FrontHyps sealed D ==>
    !rules. EVERY (rule_sound sealed D) rules ==>
    !fuel. chk_sound sealed D (fchk rules fuel)”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "forall2b_sound" then 2 else 0)
 then print ("BURI_GOAL JitFrontCheck.JitFrontCheck." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitFrontCheck.JitFrontCheck." goals;
val _ = export_theory();
