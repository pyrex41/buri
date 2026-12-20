open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitLowerRelTheory buriJitLowerCheckTheory;
val _ = new_theory "buriJitNorm";

Datatype:
 nexpr = NConst buriKLValue$value | NVar (num list)
       | NIf nexpr nexpr nexpr | NAnd nexpr nexpr | NOr nexpr nexpr
       | NLet (num list) nexpr nexpr | NDo nexpr nexpr
       | NLambda (num list) nexpr | NFreeze nexpr
       | NPrim (num list) (nexpr list) | NCall (num list) (nexpr list)
       | NApply0 nexpr | NApply1 nexpr nexpr | NTrap nexpr (num list) nexpr
End
(* nexpr_induction supplies the nested list induction principle. *)
Definition cons_name_def:
 cons_name = kw "cons"
End
Definition raise_cond_name_def:
 raise_cond_name = kw "raise-cond"
End
Definition inlining_name_def:
 inlining_name = kw "shen-jit.lower.inlining"
End
Definition stage0_inlining_name_def:
 stage0_inlining_name = kw "stage0.lower.inlining"
End
Definition is_marker_name_def:
 is_marker_name x = (text_eqb x inlining_name \/ text_eqb x stage0_inlining_name)
End
Definition do_name_def:
 do_name = kw "do"
End
Definition erase_const_def:
 (erase_const (VNum n) = SOME (ENum n)) /\
 (erase_const (buriKLValue$VStr t) = SOME (EStr t)) /\
 (erase_const (buriKLValue$VSym s) = SOME (ESym s)) /\
 (erase_const (buriKLValue$VBool b) = SOME (EBool b)) /\
 (erase_const buriKLValue$VNil = SOME ENil) /\
 (erase_const (VCons a d) = case (erase_const a,erase_const d) of
    (SOME ea,SOME ed) => SOME (ECall cons_name [ea;ed]) | _ => NONE) /\
 (erase_const _ = NONE)
End
Definition is_sym_def:
 (is_sym (ESym _) = T) /\ (is_sym _ = F)
End
Definition marker_def:
 marker x ev eb = (is_marker_name x /\ is_sym ev /\ ~bound (vars eb) x)
End
Definition erase_def:
 (erase sc (NConst v) = erase_const v) /\
 (erase sc (NVar x) = if bound sc x then SOME (EVar x) else NONE) /\
 (erase sc (NIf c a b) = case (erase sc c,erase sc a,erase sc b) of
    (SOME ec,SOME ea,SOME eb) => SOME (EIf ec ea eb) | _ => NONE) /\
 (erase sc (NAnd a b) = case (erase sc a,erase sc b) of
    (SOME ea,SOME eb) => SOME (EAnd ea eb) | _ => NONE) /\
 (erase sc (NOr a b) = case (erase sc a,erase sc b) of
    (SOME ea,SOME eb) => SOME (EOr ea eb) | _ => NONE) /\
 (erase sc (NLet x v b) = case (erase sc v,erase (x::sc) b) of
    (SOME ev,SOME eb) => if marker x ev eb then SOME eb else SOME (ELet x ev eb)
    | _ => NONE) /\
 (erase sc (NDo a b) = case (erase sc a,erase sc b) of
    (SOME ea,SOME eb) => SOME (ECall do_name [ea;eb]) | _ => NONE) /\
 (erase sc (NLambda x b) = OPTION_MAP (ELam x) (erase (x::sc) b)) /\
 (erase sc (NFreeze b) = OPTION_MAP EFreeze (erase sc b)) /\
 (erase sc (NPrim opr l) =
    if text_eqb opr raise_cond_name then (if l = [] then SOME (ECond []) else NONE)
    else case erase_args sc l of NONE => NONE | SOME es =>
      (case prim_of_name opr of NONE => SOME (ECall opr es)
       | SOME p => if LENGTH es = prim_arity p then SOME (ECall opr es) else NONE)) /\
 (erase sc (NCall f l) = OPTION_MAP (ECall f) (erase_args sc l)) /\
 (erase sc (NApply0 f) = OPTION_MAP (\ef. EApp ef []) (erase sc f)) /\
 (erase sc (NApply1 f a) = case (erase sc f,erase sc a) of
    (SOME ef,SOME ea) => SOME (EApp ef [ea]) | _ => NONE) /\
 (erase sc (NTrap b x h) = case (erase sc b,erase (x::sc) h) of
    (SOME eb,SOME eh) => SOME (ETrap eb (ELam x eh)) | _ => NONE) /\
 (erase_args sc [] = SOME []) /\
 (erase_args sc (a::l) = case (erase sc a,erase_args sc l) of
    (SOME e,SOME es) => SOME (e::es) | _ => NONE)
End
Definition port_prims_def:
 (port_prims (NConst v) = []) /\
 (port_prims (NVar _) = []) /\
 (port_prims (NIf c a b) = port_prims c ++ port_prims a ++ port_prims b) /\
 (port_prims (NAnd a b) = port_prims a ++ port_prims b) /\
 (port_prims (NOr a b) = port_prims a ++ port_prims b) /\
 (port_prims (NLet _ a b) = port_prims a ++ port_prims b) /\
 (port_prims (NDo a b) = port_prims a ++ port_prims b) /\
 (port_prims (NLambda _ b) = port_prims b) /\
 (port_prims (NFreeze b) = port_prims b) /\
 (port_prims (NPrim opr l) = (if text_eqb opr raise_cond_name then [] else case prim_of_name opr of SOME _ => [] | NONE => [opr]) ++ port_prims_list l) /\
 (port_prims (NCall _ l) = port_prims_list l) /\
 (port_prims (NApply0 b) = port_prims b) /\
 (port_prims (NApply1 a b) = port_prims a ++ port_prims b) /\
 (port_prims (NTrap a _ b) = port_prims a ++ port_prims b) /\
 (port_prims_list [] = []) /\
 (port_prims_list (a::l) = port_prims a ++ port_prims_list l)
End
Definition folded_def:
 (folded (NConst v) = case v of VCons _ _ => (1:num) | _ => 0) /\
 (folded (NVar _) = 0) /\
 (folded (NIf c a b) = folded c + folded a + folded b) /\
 (folded (NAnd a b) = folded a + folded b) /\
 (folded (NOr a b) = folded a + folded b) /\
 (folded (NLet _ a b) = folded a + folded b) /\
 (folded (NDo a b) = folded a + folded b) /\
 (folded (NLambda _ b) = folded b) /\
 (folded (NFreeze b) = folded b) /\
 (folded (NPrim opr l) = folded_list l) /\
 (folded (NCall _ l) = folded_list l) /\
 (folded (NApply0 b) = folded b) /\
 (folded (NApply1 a b) = folded a + folded b) /\
 (folded (NTrap a _ b) = folded a + folded b) /\
 (folded_list [] = 0) /\
 (folded_list (a::l) = folded a + folded_list l)
End
Definition atom_def:
 atom v = case v of VNum _ => T | buriKLValue$VStr _ => T
  | buriKLValue$VSym _ => T | buriKLValue$VBool _ => T | buriKLValue$VNil => T | _ => F
End
Definition data_def:
 (data (VCons a d) = (data a /\ data d)) /\ (data v = atom v)
End
Inductive taus:
 (!c. taus R P c c) /\
 (!c c1 c2. next_r R P c = MTau c1 /\ taus R P c1 c2 ==> taus R P c c2)
End
Definition cdepth_def:
 (cdepth (VCons a d) = SUC (MAX (cdepth a) (cdepth d))) /\ (cdepth _ = 0)
End
Definition room_def:
 room P d (k:frame list) = case P.stack_limit of NONE => T | SOME n => LENGTH k + d <= n
End
Definition kl_shaped_def:
 (kl_shaped sc (NConst v) = atom v) /\
 (kl_shaped sc (NVar x) = bound sc x) /\
 (kl_shaped sc (NIf c a b) = (kl_shaped sc c /\ kl_shaped sc a /\ kl_shaped sc b)) /\
 (kl_shaped sc (NAnd a b) = (kl_shaped sc a /\ kl_shaped sc b)) /\
 (kl_shaped sc (NOr a b) = (kl_shaped sc a /\ kl_shaped sc b)) /\
 (kl_shaped sc (NLet x v b) = (~is_marker_name x /\ kl_shaped sc v /\ kl_shaped (x::sc) b)) /\
 (kl_shaped sc (NDo a b) = (kl_shaped sc a /\ kl_shaped sc b)) /\
 (kl_shaped sc (NLambda x b) = kl_shaped (x::sc) b) /\
 (kl_shaped sc (NFreeze b) = kl_shaped sc b) /\
 (kl_shaped sc (NPrim opr l) = case prim_of_name opr of NONE => F | SOME p =>
   ~text_eqb opr raise_cond_name /\ LENGTH l = prim_arity p /\ kl_shaped_list sc l) /\
 (kl_shaped sc (NCall _ l) = kl_shaped_list sc l) /\
 (kl_shaped sc (NApply0 b) = kl_shaped sc b) /\
 (kl_shaped sc (NApply1 a b) = (kl_shaped sc a /\ kl_shaped sc b)) /\
 (kl_shaped sc (NTrap b x h) = (kl_shaped sc b /\ kl_shaped (x::sc) h)) /\
 (kl_shaped_list sc [] = T) /\
 (kl_shaped_list sc (a::l) = (kl_shaped sc a /\ kl_shaped_list sc l))
End

val goals = [
 ("nexpr_ind'", ``!Q.
    (!v. Q (NConst v)) ==>
    (!x. Q (NVar x)) ==>
    (!c a b. Q c ==> Q a ==> Q b ==> Q (NIf c a b)) ==>
    (!a b. Q a ==> Q b ==> Q (NAnd a b)) ==>
    (!a b. Q a ==> Q b ==> Q (NOr a b)) ==>
    (!x v b. Q v ==> Q b ==> Q (NLet x v b)) ==>
    (!a b. Q a ==> Q b ==> Q (NDo a b)) ==>
    (!x b. Q b ==> Q (NLambda x b)) ==>
    (!b. Q b ==> Q (NFreeze b)) ==>
    (!opr l. EVERY Q l ==> Q (NPrim opr l)) ==>
    (!f l. EVERY Q l ==> Q (NCall f l)) ==>
    (!f. Q f ==> Q (NApply0 f)) ==>
    (!f a. Q f ==> Q a ==> Q (NApply1 f a)) ==>
    (!b e h. Q b ==> Q h ==> Q (NTrap b e h)) ==>
    !n. Q n``),
 ("erase_const_defined", ``!v. data v ==> ?e. erase_const v = SOME e``),
 ("erase_const_data", ``!v e. erase_const v = SOME e ==> data v``),
 ("erase_const_atom", ``!v e. atom v ==> erase_const v = SOME e ==> lit_val e = SOME v``),
 ("erase_const_closed", ``!v e. erase_const v = SOME e ==> vars e = []``),
 ("taus_trans", ``!R P a b c.
   taus R P a b ==> taus R P b c ==> taus R P a c``),
 ("erase_const_eval", ``!R P v e rho k st.
   erase_const v = SOME e ==>
   lookup cons_name st.gfuns = SOME (FPrim buriKLSyntax$PCons) ==>
   room P (cdepth v) k ==>
   taus R P <|ctl := Eval rho e; kont := k; mem := st|>
            <|ctl := Ret v; kont := k; mem := st|>``),
 ("args_length", ``!(f:nexpr -> expr option) l es.
   FOLDR (\a rest. case (f a,rest) of
     (SOME e,SOME tail) => SOME (e::tail) | _ => NONE) (SOME []) l = SOME es ==>
   LENGTH es = LENGTH l``),
 ("args_defined", ``!(f:nexpr -> expr option) (g:nexpr -> bool) l.
   EVERY (\n. g n = T ==> ?e. f n = SOME e) l ==>
   EVERY g l = T ==>
   ?es. FOLDR (\a rest. case (f a,rest) of
     (SOME e,SOME tail) => SOME (e::tail) | _ => NONE) (SOME []) l = SOME es``),
 ("erase_kl_shaped", ``!n sc. kl_shaped sc n = T ==> ?e. erase sc n = SOME e``),
 ("erase_marker", ``!sc x v b ev eb.
   erase sc v = SOME ev ==> erase (x :: sc) b = SOME eb ==>
   erase sc (NLet x v b) = SOME (if marker x ev eb then eb else ELet x ev eb)``),
 ("marker_dead", ``!x ev eb. marker x ev eb = T ==>
   (x = inlining_name \/ x = stage0_inlining_name) /\
   (?s. ev = ESym s) /\ ~MEM x (vars eb)``),
 ("erase_do", ``!sc a b e. erase sc (NDo a b) = SOME e ==>
   ?ea eb. erase sc a = SOME ea /\ erase sc b = SOME eb /\
   e = ECall do_name [ea; eb]``),
 ("erase_not_injective_fold", ``
   erase [] (NConst (VCons (VNum (NInt 1)) buriKLValue$VNil)) =
   erase [] (NPrim cons_name [NConst (VNum (NInt 1)); NConst buriKLValue$VNil])``),
 ("erase_not_injective_call", ``
   erase [] (NCall cons_name [NConst (VNum (NInt 1)); NConst buriKLValue$VNil]) =
   erase [] (NPrim cons_name [NConst (VNum (NInt 1)); NConst buriKLValue$VNil])``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitNorm.JitNorm." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitNorm.JitNorm." goals;
val _ = export_theory();
