open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     pairTheory optionTheory stringTheory buriObservationTheory
     buriJitBytecodeTheory buriJitMachineTheory buriJitLoaderTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLParseTheory buriKLPortTheory
     buriJitLowerRelTheory buriJitLowerCheckTheory buriJitLowerStepTheory
     buriJitLowerStage0Theory buriJitNormTheory buriJitNormStage0Theory
     buriJitKRefTheory;
val _ = new_theory "buriJitFrontD";
val _ = numLib.prefer_num();

Datatype:
 row = <| r_name : num list; r_params : num list list; r_src : expr;
          r_nf : nexpr; r_low : expr; r_code : code |>
End

Definition decode_row_def:
 decode_row form norm sbc =
   case (parse [] (to_value form),to_val sbc) of
     (SOME (EDefun f ps b),VPair (buriJitMachine$VSym _)
       (VPair (buriJitMachine$VSym g) (VPair code buriJitMachine$VNil))) =>
       if lower_sym f <> g then NONE else
       (case decode_entry norm of
          NONE => NONE
        | SOME ((f',ps'),n) =>
          if ~(text_eqb f f' /\ names_eqb ps ps') then NONE else
          (case (erase ps n,build_code prim_tree 64 code) of
             (SOME e,LOk c) =>
               SOME <| r_name := f; r_params := ps; r_src := b;
                       r_nf := n; r_low := e; r_code := c |>
           | _ => NONE))
   | _ => NONE
End

Definition rows_of_def:
 (rows_of [] ns ss = if NULL ns /\ NULL ss then SOME [] else NONE) /\
 (rows_of (f::fs) ns ss =
   case (ns,ss) of
     (n::nt,s::st) =>
       (case rows_of fs nt st of
          NONE => NONE
        | SOME rs => SOME (case decode_row f n s of
                              SOME r => r::rs | NONE => rs))
   | _ => NONE)
End

Definition find_row_def:
 find_row rows f = FIND (\r. text_eqb r.r_name f) rows
End

Definition codes_def:
 codes rows = MAP (\r. (r.r_name,r.r_code)) rows
End

Definition markers_def:
 (markers (NConst _) = ([] : num list list)) /\
 (markers (NVar _) = []) /\
 (markers (NIf c a b) = markers c ++ markers a ++ markers b) /\
 (markers (NAnd a b) = markers a ++ markers b) /\
 (markers (NOr a b) = markers a ++ markers b) /\
 (markers (NLet x v b) =
    (if is_marker_name x then
       (case v of NConst (buriKLValue$VSym f) => [f] | _ => [])
     else []) ++ markers v ++ markers b) /\
 (markers (NDo a b) = markers a ++ markers b) /\
 (markers (NLambda _ b) = markers b) /\
 (markers (NFreeze b) = markers b) /\
 (markers (NPrim _ l) = markers_list l) /\
 (markers (NCall _ l) = markers_list l) /\
 (markers (NApply0 b) = markers b) /\
 (markers (NApply1 a b) = markers a ++ markers b) /\
 (markers (NTrap a _ b) = markers a ++ markers b) /\
 (markers_list [] = []) /\
 (markers_list (a::l) = markers a ++ markers_list l)
End

Definition calls_def:
 (calls e =
   case e of
     ECall f args => f :: calls_es args
   | ELam _ b => calls b
   | EFreeze b => calls b
   | EType b => calls b
   | EDefun _ _ b => calls b
   | ELet _ a b => calls a ++ calls b
   | EAnd a b => calls a ++ calls b
   | EOr a b => calls a ++ calls b
   | ETrap a b => calls a ++ calls b
   | EIf c a b => calls c ++ calls a ++ calls b
   | ECond cl => calls_cl cl
   | EApp h args => calls h ++ calls_es args
   | _ => []) /\
 (calls_cl [] = []) /\
 (calls_cl ((c,b)::xs) = calls c ++ calls b ++ calls_cl xs) /\
 (calls_es [] = []) /\
 (calls_es (a::xs) = calls a ++ calls_es xs)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e
   | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition thaw_name_def:
 thaw_name = buriKLParse$kw "thaw"
End

Definition protect_name_def:
 protect_name = buriKLParse$kw "protect"
End

Definition bind_name_def:
 bind_name = buriKLParse$kw "shen.bind!"
End

Definition plus_name_def:
 plus_name = buriKLParse$kw "+"
End

Definition minus_name_def:
 minus_name = buriKLParse$kw "-"
End

Definition deref_eq_name_def:
 deref_eq_name = buriKLParse$kw "shen-jit.deref="
End

Definition unify_name_def:
 unify_name = buriKLParse$kw "shen-jit.unify="
End

Definition unify_bang_name_def:
 unify_bang_name = buriKLParse$kw "shen-jit.unify=!"
End

Definition bindv_name_def:
 bindv_name = buriKLParse$kw "shen.bindv"
End

Definition unwind_name_def:
 unwind_name = buriKLParse$kw "shen.unwind"
End

Definition kernel_names_def:
 kernel_names = [buriJitNorm$do_name; thaw_name; protect_name]
End

Definition ex_sub_def:
 (ex_sub P e <=> P e \/
   (case e of
     ECall _ args => ex_sub_es P args
   | ELam _ b => ex_sub P b
   | EFreeze b => ex_sub P b
   | EType b => ex_sub P b
   | EDefun _ _ b => ex_sub P b
   | ELet _ a b => ex_sub P a \/ ex_sub P b
   | EAnd a b => ex_sub P a \/ ex_sub P b
   | EOr a b => ex_sub P a \/ ex_sub P b
   | ETrap a b => ex_sub P a \/ ex_sub P b
   | EIf c a b => ex_sub P c \/ ex_sub P a \/ ex_sub P b
   | ECond cl => ex_sub_cl P cl
   | EApp h args => ex_sub P h \/ ex_sub_es P args
   | _ => F)) /\
 (ex_sub_cl P [] <=> F) /\
 (ex_sub_cl P ((c,b)::xs) <=> ex_sub P c \/ ex_sub P b \/ ex_sub_cl P xs) /\
 (ex_sub_es P [] <=> F) /\
 (ex_sub_es P (a::xs) <=> ex_sub P a \/ ex_sub_es P xs)
Termination
 WF_REL_TAC `measure (\z. case z of INL (p,e) => expr_size e
   | INR (INL (p,cs)) => expr1_size cs | INR (INR (p,es)) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition frozen_bind_def:
 frozen_bind e = case e of
   ECall f [a;b;c;EFreeze d] => buriKLSyntax$text_eqb f bind_name
 | _ => F
End

Definition bind_on_var_def:
 bind_on_var x e = case e of
   ECall f [a;b;c;EVar y] => buriKLSyntax$text_eqb f bind_name /\ buriKLSyntax$text_eqb x y
 | _ => F
End

Definition let_frozen_bind_def:
 let_frozen_bind e = case e of
   ELet x (EFreeze a) b => ex_sub (bind_on_var x) b
 | _ => F
End

Definition kernel_used_def:
 kernel_used b =
   FILTER (\k. EXISTS (buriKLSyntax$text_eqb k) (calls b)) kernel_names ++
   (if ex_sub (\e. frozen_bind e \/ let_frozen_bind e) b then [bind_name] else [])
End

Definition has_do_def:
 (has_do (NConst v) = F) /\
 (has_do (NVar _) = F) /\
 (has_do (NIf c a b) = (has_do c \/ has_do a \/ has_do b)) /\
 (has_do (NAnd a b) = (has_do a \/ has_do b)) /\
 (has_do (NOr a b) = (has_do a \/ has_do b)) /\
 (has_do (NLet _ a b) = (has_do a \/ has_do b)) /\
 (has_do (NDo _ _) = T) /\
 (has_do (NLambda _ b) = has_do b) /\
 (has_do (NFreeze b) = has_do b) /\
 (has_do (NPrim _ l) = has_do_list l) /\
 (has_do (NCall _ l) = has_do_list l) /\
 (has_do (NApply0 b) = has_do b) /\
 (has_do (NApply1 a b) = (has_do a \/ has_do b)) /\
 (has_do (NTrap a _ b) = (has_do a \/ has_do b)) /\
 (has_do_list [] = F) /\
 (has_do_list (a::l) = (has_do a \/ has_do_list l))
End

Definition mclose_def:
 (mclose 0 rows todo acc = acc) /\
 (mclose (SUC fuel) rows todo acc =
   case todo of
     [] => acc
   | f::rest =>
       if EXISTS (buriKLSyntax$text_eqb f) acc then mclose fuel rows rest acc
       else mclose fuel rows
         (rest ++ (case find_row rows f of SOME r => markers r.r_nf | NONE => []))
         (acc ++ [f]))
End

Definition mfuel_def:
 mfuel rows (todo:num list list) =
   SUC (LENGTH todo + FOLDL (\a r. a + SUC (LENGTH (markers r.r_nf))) 0 rows)
End

Definition dedup_def:
 (dedup [] = []) /\
 (dedup (x::xs) = x::FILTER (\y. ~buriKLSyntax$text_eqb x y) (dedup xs))
End

Definition has_ncall_def:
 (has_ncall p (NConst v) = F) /\
 (has_ncall p (NVar _) = F) /\
 (has_ncall p (NIf c a b) = (has_ncall p c \/ has_ncall p a \/ has_ncall p b)) /\
 (has_ncall p (NAnd a b) = (has_ncall p a \/ has_ncall p b)) /\
 (has_ncall p (NOr a b) = (has_ncall p a \/ has_ncall p b)) /\
 (has_ncall p (NLet _ a b) = (has_ncall p a \/ has_ncall p b)) /\
 (has_ncall p (NDo a b) = (has_ncall p a \/ has_ncall p b)) /\
 (has_ncall p (NLambda _ b) = has_ncall p b) /\
 (has_ncall p (NFreeze b) = has_ncall p b) /\
 (has_ncall p (NPrim _ l) = has_ncall_list p l) /\
 (has_ncall p (NCall f l) = (p f \/ has_ncall_list p l)) /\
 (has_ncall p (NApply0 b) = has_ncall p b) /\
 (has_ncall p (NApply1 a b) = (has_ncall p a \/ has_ncall p b)) /\
 (has_ncall p (NTrap a _ b) = (has_ncall p a \/ has_ncall p b)) /\
 (has_ncall_list p [] = F) /\
 (has_ncall_list p (a::l) = (has_ncall p a \/ has_ncall_list p l))
End

Definition port_used_def:
 port_used n =
   (if has_ncall (buriKLSyntax$text_eqb deref_eq_name) n then [deref_eq_name] else []) ++
   (if has_ncall (\f. buriKLSyntax$text_eqb f unify_name \/ buriKLSyntax$text_eqb f unify_bang_name) n
    then [unify_name;unify_bang_name] else [])
End

Definition D_names_def:
 D_names rows r =
   let ms = markers r.r_nf in
   dedup ((if has_do r.r_nf then [do_name] else []) ++ kernel_used r.r_src ++
          port_used r.r_nf ++ mclose (mfuel rows ms) rows ms [])
End

Definition D_low_def:
 (D_low rows [] = SOME []) /\
 (D_low rows (f::ns) =
   case (find_row rows f, D_low rows ns) of
     (SOME r,SOME d) => SOME ((f,FUser r.r_params r.r_low)::d)
   | _ => NONE)
End

Definition D_of_def:
 D_of rows f =
   case find_row rows f of
     SOME r => D_low rows (D_names rows r)
   | NONE => NONE
End

Definition D_src_def:
 (D_src rows [] = []) /\
 (D_src rows (f::ns) =
   case find_row rows f of
     SOME r => r.r_src::D_src rows ns
   | NONE => D_src rows ns)
End

Definition fresh_front_def:
 fresh_front ns rows b0 ns_list = buriJitKRef$fresh_ok ns (b0::D_src rows ns_list)
End

Definition D_compiled'_def:
 D_compiled' D cs = EVERY (\p. case SND p of
   FUser ps b =>
     (case buriKLValue$lookup (FST p) cs of
        SOME c => code_arity c = LENGTH ps /\ code_entry c = NONE /\ check_fn c ps b
      | NONE => F)
   | FPrim _ => T) D
End

Definition D_compiled'_spec_statement_def:
 D_compiled'_spec_statement <=>
   !D cs. D_compiled' D cs = T ==>
     !f ps b. MEM (f,FUser ps b) D ==>
       ?c. buriKLValue$lookup f cs = SOME c /\ code_arity c = LENGTH ps /\
           code_entry c = NONE /\ CompFn c ps b
End

Datatype:
 cblk = KApp | KLam | KFreeze | KTrap | KDefun
      | KPrim (num list) | KArity (num list) | KEq | KCall (num list) num
End

Definition strip_type_def:
 (strip_type (EType a) = strip_type a) /\
 (strip_type e = e)
End

Definition is_lit_def:
 is_lit e = IS_SOME (buriJitLowerRel$lit_val (strip_type e))
End

Definition is_true_lit_def:
 is_true_lit e = (e = EBool T)
End

Definition is_call_to_def:
 is_call_to f n i =
   case i of
     ICall _ _ g m => g = lower_sym f /\ m = n
   | ICallSealed _ _ g m => g = lower_sym f /\ m = n
   | ITail _ g m => g = lower_sym f /\ m = n
   | ITailSealed _ g m => g = lower_sym f /\ m = n
   | _ => F
End

Definition has_call_def:
 has_call c f n = EXISTS (is_call_to f n) (code_ins c)
End

Definition prim_gate_def:
 prim_gate f args =
   case buriJitLowerRel$prim_of_name f of
     NONE => []
   | SOME p =>
     (case buriJitLowerRel$pmap p of
        NONE => [KPrim f]
      | SOME q =>
        (if LENGTH args = buriKLSyntax$prim_arity p /\ LENGTH args <> 0
         then [] else [KArity f]) ++
        (if buriJitLowerCheck$q_eqb q buriJitMachine$PEq then
           (if EXISTS is_lit args then [] else [KEq])
         else []))
End

Definition cblk_of_def:
 (cblk_of c (ENum x) = []) /\
 (cblk_of c (EStr x) = []) /\
 (cblk_of c (ESym x) = []) /\
 (cblk_of c (EBool x) = []) /\
 (cblk_of c ENil = []) /\
 (cblk_of c (EVar x) = []) /\
 (cblk_of c (EType a) = cblk_of c a) /\
 (cblk_of c (ELet x a b) = cblk_of c a ++ cblk_of c b) /\
 (cblk_of c (EAnd a b) = cblk_of c a ++ cblk_of c b) /\
 (cblk_of c (EOr a b) = cblk_of c a ++ cblk_of c b) /\
 (cblk_of c (EIf t a b) = cblk_of c t ++ cblk_of c a ++ cblk_of c b) /\
 (cblk_of c (ECond cl) = cblk_of_cl c cl) /\
 (cblk_of c (ECall f args) =
   (case buriJitLowerRel$prim_of_name f of
      SOME p => prim_gate f args
    | NONE => if has_call c f (LENGTH args) then [] else [KCall f (LENGTH args)]) ++
   cblk_of_es c args) /\
 (cblk_of c (EApp h args) = KApp :: (cblk_of c h ++ cblk_of_es c args)) /\
 (cblk_of c (ELam x b) = KLam :: cblk_of c b) /\
 (cblk_of c (EFreeze b) = KFreeze :: cblk_of c b) /\
 (cblk_of c (ETrap a b) = KTrap :: (cblk_of c a ++ cblk_of c b)) /\
 (cblk_of c (EDefun f ps b) = KDefun :: cblk_of c b) /\
 (cblk_of_cl c [] = []) /\
 (cblk_of_cl c ((t,a)::rest) =
   if is_true_lit t then cblk_of c a
   else cblk_of c t ++ cblk_of c a ++ cblk_of_cl c rest) /\
 (cblk_of_es c [] = []) /\
 (cblk_of_es c (a::rest) = cblk_of c a ++ cblk_of_es c rest)
Termination
 WF_REL_TAC `measure (\z. case z of INL (c,e) => expr_size e
   | INR (INL (c,cs)) => expr1_size cs | INR (INR (c,es)) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition sfx_def:
 sfx (r : buriJitMachine$instr list) r' = ?q. r = q ++ r'
End

Datatype:
 dfail = DNoCode | DShape | DBlk (cblk list) | DOther
End

Definition D_why_def:
 D_why D cs =
 FLAT (MAP (\p. case SND p of
   FPrim _ => []
 | FUser ps b =>
   (case buriKLValue$lookup (FST p) cs of
      NONE => [(FST p,DNoCode)]
    | SOME c =>
      if ~(code_arity c = LENGTH ps /\ code_entry c = NONE)
      then [(FST p,DShape)]
      else case cblk_of c b of
        [] => if check_fn c ps b then [] else [(FST p,DOther)]
      | bs => [(FST p,DBlk bs)])) D)
End

Definition D_has_inline_callee_def:
 D_has_inline_callee D (f:num list) ps eF <=> MEM (f,FUser ps eF) D
End
Definition D_has_kernel_thaw_def:
 D_has_kernel_thaw D <=> ?v. MEM (thaw_name,FUser [v] (EApp (EVar v) [])) D
End
Definition D_has_kernel_protect_def:
 D_has_kernel_protect D <=> ?v. MEM (protect_name,FUser [v] (EVar v)) D
End
Definition D_has_kernel_do_def:
 D_has_kernel_do D <=>
   ?v1 v2. v1 <> v2 /\ MEM (buriJitNorm$do_name,FUser [v1;v2] (EVar v2)) D
End
Definition D_has_bind_def:
 D_has_bind D <=> ?ps b. MEM (bind_name,FUser ps b) D /\ LENGTH ps = 4
End
Definition D_prims_fold_def:
 D_prims_fold D <=>
   MEM (plus_name,FPrim buriKLSyntax$PAdd) D /\ MEM (minus_name,FPrim buriKLSyntax$PSub) D
End
Definition D_has_port_deref_eq_def:
 D_has_port_deref_eq D <=> ?ps b. MEM (deref_eq_name,FUser ps b) D /\ LENGTH ps = 3
End
Definition D_has_port_unify_def:
 D_has_port_unify D <=>
   (?ps b. MEM (unify_name,FUser ps b) D /\ LENGTH ps = 4) /\
   (?ps b. MEM (unify_bang_name,FUser ps b) D /\ LENGTH ps = 4)
End
Definition D_has_port_bindv_def:
 D_has_port_bindv D <=> ?ps b. D_has_inline_callee D bindv_name ps b /\ LENGTH ps = 3
End
Definition D_has_port_unwind_def:
 D_has_port_unwind D <=> ?ps b. D_has_inline_callee D unwind_name ps b /\ LENGTH ps = 3
End
Definition D_cons_prim_def:
 D_cons_prim s <=>
   buriKLValue$lookup buriJitNorm$cons_name s.gfuns = SOME (FPrim buriKLSyntax$PCons)
End

Definition num_eqb_def:
 (num_eqb (NInt x) (NInt y) = (x = y)) /\
 (num_eqb (NFloat x) (NFloat y) = (x = y)) /\
 (num_eqb _ _ = F)
End

Definition var_ok_def:
 (var_ok [] x y = buriKLSyntax$text_eqb x y) /\
 (var_ok ((a,b)::rn) x y =
   if buriKLSyntax$text_eqb a x then buriKLSyntax$text_eqb b y
   else if buriKLSyntax$text_eqb b y then F else var_ok rn x y)
End

Definition binder_ok_def:
 binder_ok x y <=>
   ~buriKLSyntax$text_eqb x buriKLPort$id_key /\
   ~buriKLSyntax$text_eqb y buriKLPort$id_key
End

Definition aeq_def:
 (aeq rn (ENum x) rhs = (case rhs of (ENum y) => num_eqb x y | _ => F)) /\
 (aeq rn (EStr x) rhs = (case rhs of (EStr y) => buriKLSyntax$text_eqb x y | _ => F)) /\
 (aeq rn (ESym x) rhs = (case rhs of (ESym y) => buriKLSyntax$text_eqb x y | _ => F)) /\
 (aeq rn (EBool x) rhs = (case rhs of (EBool y) => (x = y) | _ => F)) /\
 (aeq rn ENil rhs = (case rhs of ENil => T | _ => F)) /\
 (aeq rn (EVar x) rhs = (case rhs of (EVar y) => var_ok rn x y | _ => F)) /\
 (aeq rn (ELam x a) rhs = (case rhs of (ELam y b) => (binder_ok x y /\ aeq ((x,y)::rn) a b) | _ => F)) /\
 (aeq rn (ELet x a c) rhs = (case rhs of (ELet y b d) => (binder_ok x y /\ aeq rn a b /\ aeq ((x,y)::rn) c d) | _ => F)) /\
 (aeq rn (EIf x a c) rhs = (case rhs of (EIf y b d) => (aeq rn x y /\ aeq rn a b /\ aeq rn c d) | _ => F)) /\
 (aeq rn (EAnd a c) rhs = (case rhs of (EAnd b d) => (aeq rn a b /\ aeq rn c d) | _ => F)) /\
 (aeq rn (EOr a c) rhs = (case rhs of (EOr b d) => (aeq rn a b /\ aeq rn c d) | _ => F)) /\
 (aeq rn (ETrap a c) rhs = (case rhs of (ETrap b d) => (aeq rn a b /\ aeq rn c d) | _ => F)) /\
 (aeq rn (ECond xs) rhs = (case rhs of (ECond ys) => aeq_cl rn xs ys | _ => F)) /\
 (aeq rn (EFreeze a) rhs = (case rhs of (EFreeze b) => aeq rn a b | _ => F)) /\
 (aeq rn (EType a) rhs = (case rhs of (EType b) => aeq rn a b | _ => F)) /\
 (aeq rn (EDefun f ps a) rhs = F) /\
 (aeq rn (EApp a xs) rhs = (case rhs of (EApp b ys) => (aeq rn a b /\ aeq_es rn xs ys) | _ => F)) /\
 (aeq rn (ECall f xs) rhs = (case rhs of (ECall g ys) => (buriKLSyntax$text_eqb f g /\ aeq_es rn xs ys) | _ => F)) /\
 (aeq_cl rn [] [] = T) /\
 (aeq_cl rn ((a,c)::xs) ((b,d)::ys) =
   (aeq rn a b /\ aeq rn c d /\ aeq_cl rn xs ys)) /\
 (aeq_cl rn _ _ = F) /\
 (aeq_es rn [] [] = T) /\
 (aeq_es rn (a::xs) (b::ys) = (aeq rn a b /\ aeq_es rn xs ys)) /\
 (aeq_es rn _ _ = F)
Termination
 WF_REL_TAC `measure (\z. case z of INL (rn,e,r) => expr_size e
   | INR (INL (rn,cs,r)) => expr1_size cs | INR (INR (rn,es,r)) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition aeq_sound_statement_def:
 aeq_sound_statement sealed defs <=>
   !g e0 e. buriJitKRef$D_wf sealed defs ==> buriJitKRef$scoped g e0 ==>
     aeq [] e0 e ==> buriJitKRef$KRef sealed defs g e0 e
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
 (expr_eqb (EDefun f ps a) rhs = (case rhs of (EDefun g qs b) => (buriKLSyntax$text_eqb f g /\ buriJitNormStage0$names_eqb ps qs /\ expr_eqb a b) | _ => F)) /\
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

Datatype:
 sarg = SInt int | SFrozen expr
End

Definition free_in_def:
 free_in (rn : (num list # num list) list) x =
   ~EXISTS (\p. buriKLSyntax$text_eqb (FST p) x) rn
End

Definition hidden_def:
 hidden (rn : (num list # num list) list) x =
   EXISTS (\p. buriKLSyntax$text_eqb (SND p) x) rn
End

Definition disjoint_def:
 disjoint xs ys = EVERY (\x. ~buriKLParse$bound ys x) xs
End

Definition small_def:
 small (z:int) = ((if z < 0 then -z else z) < 1000000000)
End

Definition sval_def:
 (sval sg rn (ENum (NInt z)) = SOME z) /\
 (sval sg rn (EVar p) =
   if free_in rn p then
     (case buriKLValue$lookup p sg of SOME (SInt z) => SOME z | _ => NONE)
   else NONE) /\
 (sval sg rn (ECall f [a;b]) =
   if buriKLSyntax$text_eqb f plus_name \/ buriKLSyntax$text_eqb f minus_name then
     (case (sval sg rn a,sval sg rn b) of
        (SOME x,SOME y) =>
          if small x /\ small y then
            SOME (if buriKLSyntax$text_eqb f plus_name then x + y else x - y)
          else NONE
      | _ => NONE)
   else NONE) /\
 (sval sg rn _ = NONE)
Termination
 WF_REL_TAC `measure (\(sg,rn,e). expr_size e)` >> simp [expr_size_def]
End

Definition take_lets_def:
 (take_lets 0 e = SOME ([],e)) /\
 (take_lets (SUC n) (ELet a v b) =
   case take_lets n b of SOME (xs,r) => SOME ((a,v)::xs,r) | NONE => NONE) /\
 (take_lets (SUC n) _ = NONE)
End

Definition fresh_seq_def:
 (fresh_seq seen [] = T) /\
 (fresh_seq seen ((a,v)::xs) =
   (disjoint (buriJitKRef$fv v) seen /\ ~buriKLParse$bound seen a /\
    fresh_seq (a::seen) xs))
End

Definition vars_are_def:
 (vars_are [] [] = T) /\
 (vars_are (EVar a::vs) (x::xs) = (buriKLSyntax$text_eqb a x /\ vars_are vs xs)) /\
 (vars_are _ _ = F)
End

Definition dsize_def:
 (dsize (ELam x b) = SUC (dsize b)) /\
 (dsize (EFreeze b) = SUC (dsize b)) /\
 (dsize (EType b) = SUC (dsize b)) /\
 (dsize (EDefun f ps b) = SUC (dsize b)) /\
 (dsize (ELet x a b) = SUC (dsize a + dsize b)) /\
 (dsize (EAnd a b) = SUC (dsize a + dsize b)) /\
 (dsize (EOr a b) = SUC (dsize a + dsize b)) /\
 (dsize (ETrap a b) = SUC (dsize a + dsize b)) /\
 (dsize (EIf c a b) = SUC (dsize c + dsize a + dsize b)) /\
 (dsize (ECond cs) = SUC (dsize_cl cs)) /\
 (dsize (EApp h es) = SUC (dsize h + dsize_es es)) /\
 (dsize (ECall f es) = SUC (dsize_es es)) /\
 (dsize _ = 1) /\
 (dsize_cl [] = 0) /\
 (dsize_cl ((a,b)::cs) = dsize a + dsize b + dsize_cl cs) /\
 (dsize_es [] = 0) /\
 (dsize_es (a::es) = dsize a + dsize_es es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e
   | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition inl_args_def:
 (inl_args go rn [] [] = T) /\
 (inl_args go rn (a::xs) (b::ys) = (go rn a b /\ inl_args go rn xs ys)) /\
 (inl_args go rn _ _ = F)
End

Definition inl_cls_def:
 (inl_cls go rn [] [] = T) /\
 (inl_cls go rn ((a,c)::xs) ((b,d)::ys) =
   (go rn a b /\ go rn c d /\ inl_cls go rn xs ys)) /\
 (inl_cls go rn _ _ = F)
End

Definition inl_cong_def:
 (inl_cong go rn (ENum x) rhs = (case rhs of (ENum y) => num_eqb x y | _ => F)) /\
 (inl_cong go rn (EStr x) rhs = (case rhs of (EStr y) => buriKLSyntax$text_eqb x y | _ => F)) /\
 (inl_cong go rn (ESym x) rhs = (case rhs of (ESym y) => buriKLSyntax$text_eqb x y | _ => F)) /\
 (inl_cong go rn (EBool x) rhs = (case rhs of (EBool y) => (x = y) | _ => F)) /\
 (inl_cong go rn ENil rhs = (case rhs of ENil => T | _ => F)) /\
 (inl_cong go rn (EVar x) rhs = (case rhs of (EVar y) => var_ok rn x y | _ => F)) /\
 (inl_cong go rn (ELam x a) rhs = (case rhs of (ELam y b) => (binder_ok x y /\ go ((x,y)::rn) a b) | _ => F)) /\
 (inl_cong go rn (ELet x a c) rhs = (case rhs of (ELet y b d) => (binder_ok x y /\ go rn a b /\ go ((x,y)::rn) c d) | _ => F)) /\
 (inl_cong go rn (EIf x a c) rhs = (case rhs of (EIf y b d) => (go rn x y /\ go rn a b /\ go rn c d) | _ => F)) /\
 (inl_cong go rn (EAnd a c) rhs = (case rhs of (EAnd b d) => (go rn a b /\ go rn c d) | _ => F)) /\
 (inl_cong go rn (EOr a c) rhs = (case rhs of (EOr b d) => (go rn a b /\ go rn c d) | _ => F)) /\
 (inl_cong go rn (ETrap a c) rhs = (case rhs of (ETrap b d) => (go rn a b /\ go rn c d) | _ => F)) /\
 (inl_cong go rn (ECond xs) rhs = (case rhs of (ECond ys) => inl_cls go rn xs ys | _ => F)) /\
 (inl_cong go rn (EFreeze a) rhs = (case rhs of (EFreeze b) => go rn a b | _ => F)) /\
 (inl_cong go rn (EType a) rhs = (case rhs of (EType b) => go rn a b | _ => F)) /\
 (inl_cong go rn (EDefun f ps a) rhs = F) /\
 (inl_cong go rn (EApp a xs) rhs = (case rhs of (EApp b ys) => (go rn a b /\ inl_args go rn xs ys) | _ => F)) /\
 (inl_cong go rn (ECall f xs) rhs = (case rhs of (ECall g ys) => (buriKLSyntax$text_eqb f g /\ inl_args go rn xs ys) | _ => F))
End

Definition inl_cut_def:
 inl_cut go D rn e0 e =
 (case e of
    ECall g xs =>
     (case buriKLValue$lookup g D of
        SOME (FUser psG eG) =>
          (case take_lets (LENGTH psG) e0 of
             SOME (fr,rest) =>
               (case take_lets (LENGTH psG) rest of
                  SOME (pl,body) =>
                    LENGTH xs = LENGTH psG /\
                    buriJitNormStage0$names_eqb (MAP FST pl) psG /\
                    vars_are (MAP SND pl) (MAP FST fr) /\
                    fresh_seq [] fr /\ disjoint (MAP FST pl) (MAP FST fr) /\
                    buriJitKRef$scoped psG body /\ inl_args go rn (MAP SND fr) xs /\
                    aeq [] body eG
                | NONE => F)
           | NONE => F)
      | _ => F)
  | _ => F)
End

Definition inl_step_def:
 inl_step go fold letdo D sg rn e0 e =
 (let congr = inl_cong go rn e0 e in
  case e0 of
    EVar p =>
      (if free_in rn p then
         (case buriKLValue$lookup p sg of
            SOME (SInt z) => (case e of ENum (NInt w) => z = w | _ => F)
          | SOME (SFrozen _) => F
          | NONE => congr)
       else congr)
  | EApp (EVar p) [] =>
      (if free_in rn p then
         (case buriKLValue$lookup p sg of
            SOME (SFrozen x) =>
              expr_eqb x e /\ EVERY (\y. ~hidden rn y) (buriJitKRef$fv x)
          | SOME (SInt _) => F
          | NONE => congr)
       else congr)
  | ECall f [_;_] =>
      (if fold /\ (buriKLSyntax$text_eqb f plus_name \/ buriKLSyntax$text_eqb f minus_name)
       then (case e of ENum (NInt c) => sval sg rn e0 = SOME c | _ => congr)
       else congr)
  | ELet x a0 b0 =>
      (case e of
         ECall d [a;b] =>
           (if letdo /\ buriKLSyntax$text_eqb d buriJitNorm$do_name /\
               ~buriKLParse$bound (buriJitKRef$fv b0) x
            then go rn a0 a /\ go rn b0 b else inl_cut go D rn e0 e)
       | ECall _ _ => inl_cut go D rn e0 e
       | _ => congr)
  | _ => congr)
End

Definition inl_eq_def:
 (inl_eq 0 fold letdo D sg rn e0 e = F) /\
 (inl_eq (SUC fuel) fold letdo D sg rn e0 e =
    inl_step (\rho lhs rhs. inl_eq fuel fold letdo D sg rho lhs rhs) fold letdo D sg rn e0 e)
End

Definition peel_def:
 (peel ([]:num list list) [] e = SOME (([],[]),e)) /\
 (peel (p::ps) (n::ns) e =
   let frozen =
     (case n of
        EFreeze x =>
          (case peel ps ns e of
             SOME ((sg,kept),r) => SOME (((p,SFrozen x)::sg,kept),r)
           | NONE => NONE)
      | _ => NONE)
   in case n of
        ENum (NInt z) =>
          (case peel ps ns e of
             SOME ((sg,kept),r) => SOME (((p,SInt z)::sg,kept),r)
           | NONE => NONE)
      | _ =>
          (case e of
             ELet a v b =>
               if expr_eqb n v then
                 (case peel ps ns b of
                    SOME ((sg,kept),r) => SOME ((sg,((a,p),v)::kept),r)
                  | NONE => NONE)
               else frozen
           | _ => frozen)) /\
 (peel _ _ _ = NONE)
End

Definition peel_params_def:
 (peel_params ([]:((num list # num list) # expr) list) e = SOME e) /\
 (peel_params (((a,p),v)::kept) e =
   case e of
     ELet q (EVar a') b =>
       if buriKLSyntax$text_eqb q p /\ buriKLSyntax$text_eqb a a'
       then peel_params kept b else NONE
   | _ => NONE)
End

Definition frozen_free_def:
 frozen_free (sg:(num list # sarg) list) xs <=>
   EVERY (\q. case SND q of
                SFrozen x => disjoint (buriJitKRef$fv x) xs
              | SInt z => T) sg
End

Definition inl_site_def:
 inl_site fold letdo defs f nargs e <=>
   case buriKLValue$lookup f defs of
     SOME (FUser ps eF) =>
       ALL_DISTINCT ps /\ buriJitKRef$scoped ps eF /\
       (case peel ps nargs e of
          SOME ((sg,kept),r) =>
            let fr = MAP (\((a,p),v). (a,v)) kept in
            let qs = MAP (\((a,q),v). q) kept in
              fresh_seq [] fr /\ disjoint qs (MAP FST fr) /\
              frozen_free sg (MAP FST fr ++ qs) /\
              (case peel_params kept r of
                 SOME body => inl_eq (SUC (dsize eF)) fold letdo defs sg [] eF body
               | NONE => F)
        | NONE => F)
   | _ => F
End

Definition bind_site_def:
 bind_site fold defs nargs e <=>
   case (buriKLValue$lookup bind_name defs,nargs) of
     (SOME (FUser [p1;p2;p3;p4] eB),[x;y;b;EFreeze ex]) =>
       ALL_DISTINCT [p1;p2;p3;p4] /\ buriJitKRef$scoped [p1;p2;p3;p4] eB /\
       (case e of
          ELet a1 x' (ELet a2 y' (ELet a3 b' body)) =>
            expr_eqb x x' /\ expr_eqb y y' /\ expr_eqb b b' /\
            fresh_seq [] [(a1,x');(a2,y');(a3,b')] /\
            binder_ok p1 a1 /\ binder_ok p2 a2 /\ binder_ok p3 a3 /\
            disjoint (buriJitKRef$fv ex) [a1;a2;a3] /\
            inl_eq (SUC (dsize eB)) fold T defs [(p4,SFrozen ex)]
              [(p3,a3);(p2,a2);(p1,a1)] eB body
        | _ => F)
   | _ => F
End

Definition inline_site_sound_statement_def:
 inline_site_sound_statement sealed defs <=>
   !fold letdo g f args0 nargs e.
     buriJitKRef$D_wf sealed defs ==>
     (fold ==> D_prims_fold defs) ==> (letdo ==> D_has_kernel_do defs) ==>
     inl_site fold letdo defs f nargs e ==>
     LIST_REL (buriJitKRef$KRef sealed defs g) args0 nargs ==>
     buriJitKRef$KRef sealed defs g (ECall f args0) e
End

Definition bind_site_sound_statement_def:
 bind_site_sound_statement sealed defs <=>
   !fold g args0 nargs e.
     buriJitKRef$D_wf sealed defs ==>
     (fold ==> D_prims_fold defs) ==> D_has_kernel_do defs ==>
     bind_site fold defs nargs e ==>
     LIST_REL (buriJitKRef$KRef sealed defs g) args0 nargs ==>
     buriJitKRef$KRef sealed defs g (ECall bind_name args0) e
End

Definition D_stats_def:
 D_stats fs ns ss =
   case rows_of fs ns ss of
     SOME rows => ((LENGTH fs,LENGTH rows),buriKLControl$nodupb (MAP (\r. r.r_name) rows))
   | NONE => ((LENGTH fs,0),F)
End

Definition D_report_def:
 D_report rows f =
   OPTION_MAP (\d. (MAP (\p. buriJitNormStage0$show (FST p)) d,D_compiled' d (codes rows)))
     (D_of rows (buriKLSyntax$of_string f))
End

Definition subterms_def:
 (subterms (ECall f xs) = ECall f xs :: subterms_es xs) /\
 (subterms (ELam x b) = ELam x b :: subterms b) /\
 (subterms (EFreeze b) = EFreeze b :: subterms b) /\
 (subterms (EType b) = EType b :: subterms b) /\
 (subterms (EDefun f ps b) = EDefun f ps b :: subterms b) /\
 (subterms (ELet x a b) = ELet x a b :: (subterms a ++ subterms b)) /\
 (subterms (EAnd a b) = EAnd a b :: (subterms a ++ subterms b)) /\
 (subterms (EOr a b) = EOr a b :: (subterms a ++ subterms b)) /\
 (subterms (ETrap a b) = ETrap a b :: (subterms a ++ subterms b)) /\
 (subterms (EIf c a b) = EIf c a b :: (subterms c ++ subterms a ++ subterms b)) /\
 (subterms (ECond cs) = ECond cs :: subterms_cl cs) /\
 (subterms (EApp h xs) = EApp h xs :: (subterms h ++ subterms_es xs)) /\
 (subterms e = [e]) /\
 (subterms_cl [] = []) /\
 (subterms_cl ((c,b)::cs) = subterms c ++ subterms b ++ subterms_cl cs) /\
 (subterms_es [] = []) /\
 (subterms_es (a::xs) = subterms a ++ subterms_es xs)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e
   | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition bind_args_def:
 bind_args e =
   case e of
     ELet a1 x (ELet a2 y (ELet a3 b (ECall d
       [ELet _ (EVar c1) (ELet _ (EVar c2) (ELet _ (EVar c3) _)); ELet _ ex _]))) =>
       if buriKLSyntax$text_eqb d buriJitNorm$do_name /\ buriKLSyntax$text_eqb a1 c1 /\
          buriKLSyntax$text_eqb a2 c2 /\ buriKLSyntax$text_eqb a3 c3
       then SOME [x;y;b;EFreeze ex] else NONE
   | _ => NONE
End

Definition bind_report_def:
 bind_report rows =
   FLAT (MAP (\r.
     let cs = FLAT (MAP (\s. case bind_args s of SOME a => [(a,s)] | NONE => [])
                          (subterms r.r_low)) in
     case cs of [] => [] | _ =>
       [((buriJitNormStage0$show r.r_name,LENGTH cs),
         case D_of rows r.r_name of
           SOME d => LENGTH (FILTER (\p. bind_site F d (FST p) (SND p)) cs)
         | NONE => 0)]) rows)
End

Definition D_holders_def:
 D_holders rows f =
   FLAT (MAP (\r. case D_of rows r.r_name of
     SOME d => (case buriKLValue$lookup f d of
                  SOME _ => [buriJitNormStage0$show r.r_name] | NONE => [])
   | NONE => []) rows)
End

Definition cblk_show_def:
 cblk_show b =
   case b of
     KApp => "apply" | KLam => "lambda" | KFreeze => "freeze"
   | KTrap => "trap" | KDefun => "defun"
   | KPrim f => "prim " ++ buriJitNormStage0$show f
   | KArity f => "arity " ++ buriJitNormStage0$show f
   | KEq => "= with no literal operand"
   | KCall f _ => "no call instruction for " ++ buriJitNormStage0$show f
End

Definition sdedup_def:
 (sdedup ([]:string list) = []) /\
 (sdedup (x::xs) = x :: FILTER (\y. ~(x = y)) (sdedup xs))
End

Definition dfail_show_def:
 dfail_show d =
   case d of
     DNoCode => ["no code object"]
   | DShape => ["arity or entry point"]
   | DBlk bs => sdedup (MAP cblk_show bs)
   | DOther => ["check_fn rejects; no blocker"]
End

Definition why_report_def:
 why_report rows f =
   OPTION_MAP (\d. MAP (\p. (buriJitNormStage0$show (FST p),dfail_show (SND p)))
                       (D_why d (codes rows)))
     (D_low rows [buriKLSyntax$of_string f])
End

Definition trailing_def:
 (trailing ps (((x,NVar y),(s:num list list))::anc) =
    if buriKLParse$bound ps x then SUC (trailing ps anc) else 0) /\
 (trailing ps _ = 0)
End

Definition isites_def:
 (isites rows sc anc (NConst v) = []) /\
 (isites rows sc anc (NVar x) = []) /\
 (isites rows sc anc (NLet x v b) =
   if is_marker_name x then
     (case v of
        NConst (buriKLValue$VSym f) =>
         let m = (case find_row rows f of SOME r => trailing r.r_params anc | NONE => 0);
             k = m + m;
             s0 = if k = 0 \/ LENGTH anc < k then sc else SND (EL (PRE k) anc)
         in [((f,m),if k <= LENGTH anc then
                    erase s0 (FOLDL (\acc ((y,w),s). NLet y w acc) (NLet x v b) (TAKE k anc))
                  else NONE)]
      | _ => []) ++ isites rows sc [] v ++ isites rows (x::sc) [] b
   else isites rows sc [] v ++ isites rows (x::sc) (((x,v),sc)::anc) b) /\
 (isites rows sc anc (NIf c a b) = isites rows sc [] c ++ isites rows sc [] a ++ isites rows sc [] b) /\
 (isites rows sc anc (NAnd a b) = isites rows sc [] a ++ isites rows sc [] b) /\
 (isites rows sc anc (NOr a b) = isites rows sc [] a ++ isites rows sc [] b) /\
 (isites rows sc anc (NDo a b) = isites rows sc [] a ++ isites rows sc [] b) /\
 (isites rows sc anc (NApply1 a b) = isites rows sc [] a ++ isites rows sc [] b) /\
 (isites rows sc anc (NTrap a x b) = isites rows sc [] a ++ isites rows (x::sc) [] b) /\
 (isites rows sc anc (NLambda x b) = isites rows (x::sc) [] b) /\
 (isites rows sc anc (NFreeze b) = isites rows sc [] b) /\
 (isites rows sc anc (NApply0 b) = isites rows sc [] b) /\
 (isites rows sc anc (NPrim p xs) = isites_all rows sc xs) /\
 (isites rows sc anc (NCall f xs) = isites_all rows sc xs) /\
 (isites_all rows sc [] = []) /\
 (isites_all rows sc (a::xs) = isites rows sc [] a ++ isites_all rows sc xs)
End

Definition infer_def:
 (infer u d (EVar p) arg = (case arg of (ENum (NInt z)) => if buriKLParse$bound u p /\ ~buriKLParse$bound d p then [(p,SInt z)] else [] | _ => [])) /\
 (infer u d (EApp (EVar p) []) rhs =
   if buriKLParse$bound u p /\ ~buriKLParse$bound d p then [(p,SFrozen rhs)] else []) /\
 (infer u d (ELam x a) arg = (case arg of (ELam y b) => infer u (x::d) a b | _ => [])) /\
 (infer u d (ELet x a c) arg = (case arg of (ELet y b e) => infer u d a b ++ infer u (x::d) c e | _ => [])) /\
 (infer u d (EIf x a c) arg = (case arg of (EIf y b e) => infer u d x y ++ infer u d a b ++ infer u d c e | _ => [])) /\
 (infer u d (EAnd a c) arg = (case arg of (EAnd b e) => infer u d a b ++ infer u d c e | _ => [])) /\
 (infer u d (EOr a c) arg = (case arg of (EOr b e) => infer u d a b ++ infer u d c e | _ => [])) /\
 (infer u d (ETrap a c) arg = (case arg of (ETrap b e) => infer u d a b ++ infer u d c e | _ => [])) /\
 (infer u d (EFreeze a) arg = (case arg of (EFreeze b) => infer u d a b | _ => [])) /\
 (infer u d (EType a) arg = (case arg of (EType b) => infer u d a b | _ => [])) /\
 (infer u d (ECond xs) arg = (case arg of (ECond ys) => infer_cl u d xs ys | _ => [])) /\
 (infer u d (EApp a xs) arg = (case arg of (EApp b ys) => infer u d a b ++ infer_es u d xs ys | _ => [])) /\
 (infer u d (ECall f xs) arg = (case arg of (ECall g ys) => infer_es u d xs ys | _ => [])) /\
 (infer u d _ _ = []) /\
 (infer_cl u d ((a,c)::xs) ((b,e)::ys) =
    infer u d a b ++ infer u d c e ++ infer_cl u d xs ys) /\
 (infer_cl u d _ _ = []) /\
 (infer_es u d (a::xs) (b::ys) = infer u d a b ++ infer_es u d xs ys) /\
 (infer_es u d _ _ = [])
Termination
 WF_REL_TAC `measure (\z. case z of INL (u,d,e,r) => expr_size e
   | INR (INL (u,d,cs,r)) => expr1_size cs | INR (INR (u,d,es,r)) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition site_nargs_def:
 site_nargs ps eF m e =
   case take_lets m e of
     NONE => NONE
   | SOME (fr,rest) =>
     case take_lets m rest of
       NONE => NONE
     | SOME (pl,body) =>
       let unk = FILTER (\p. ~EXISTS (\q. buriKLSyntax$text_eqb (FST q) p) pl) ps;
           found = infer unk [] eF body
       in OPTION_MAP (\xs. (xs,found))
         (FOLDR (\p acc. case acc of
             NONE => NONE
           | SOME xs =>
             case buriKLValue$lookup p pl of
               SOME (EVar a) => OPTION_MAP (\v. v::xs) (buriKLValue$lookup a fr)
             | SOME _ => NONE
             | NONE =>
               case buriKLValue$lookup p found of
                 SOME (SInt z) => SOME (ENum (NInt z)::xs)
               | SOME (SFrozen x) => SOME (EFreeze x::xs)
               | NONE => NONE) (SOME []) ps)
End

Datatype:
 iclass = IAlpha | IInt | IThaw | ICut | IFold | IRej | IUnrec | INoD
End

Definition site_class_def:
 site_class D f m oe =
   case (oe,buriKLValue$lookup f D) of
     (SOME e,SOME (FUser ps eF)) =>
       (case site_nargs ps eF m e of
          NONE => IUnrec
        | SOME (nargs,found) =>
            if inl_site F F [(f,FUser ps eF)] f nargs e then
              if EXISTS (\q. case SND q of SInt _ => T | _ => F) found then IInt
              else if EXISTS (\q. case SND q of SFrozen _ => T | _ => F) found then IThaw
              else IAlpha
            else if inl_site F F D f nargs e then ICut
            else if inl_site T F D f nargs e then IFold
            else IRej)
   | (NONE,SOME _) => IUnrec
   | _ => INoD
End

Definition iclass_eqb_def:
 iclass_eqb (a:iclass) b <=> (a = b)
End

Definition inl_classes_def:
 inl_classes rows =
   MAP (\r. let ss = isites rows r.r_params [] r.r_nf in
     (r.r_name,case D_of rows r.r_name of
        SOME D => MAP (\((f,m),oe). (f,site_class D f m oe)) ss
      | NONE => MAP (\((f,m),oe). (f,INoD)) ss)) rows
End

Definition inl_report_def:
 inl_report rows =
   let cl = inl_classes rows in
   let sites = FLAT (MAP SND cl) in
   let cnt = (\k. LENGTH (FILTER (\p. iclass_eqb (SND p) k) sites)) in
   let ok0 = (\k. MEM k [IAlpha; IInt; IThaw; ICut]) in
   let ok1 = (\k. ok0 k \/ iclass_eqb k IFold) in
   let withm = FILTER (\p. SND p <> []) cl in
   let counts = MAP cnt [IAlpha; IInt; IThaw; ICut; IFold; IRej; IUnrec; INoD] in
   let n0 = LENGTH (FILTER (\p. EVERY (\s. ok0 (SND s)) (SND p)) withm) in
   let n1 = LENGTH (FILTER (\p. EVERY (\s. ok1 (SND s)) (SND p)) withm) in
   let details = FLAT (MAP (\p. FLAT (MAP (\s. if ok0 (SND s) then [] else
     [((buriJitNormStage0$show (FST p),buriJitNormStage0$show (FST s)),
       case SND s of IFold => 4 | IRej => 5 | IUnrec => 6 | INoD => 7 | _ => 0)])
     (SND p))) cl) in
   ((((counts,LENGTH withm),n0),n1),TAKE 40 details)
End

Definition src_binds_drop_def:
 src_binds_drop fz x = FILTER (\p. ~buriKLSyntax$text_eqb (FST p) x) fz
End

Definition src_binds_def:
 (src_binds fz (ECall f args) =
   (if buriKLSyntax$text_eqb f bind_name then
      case args of
        [x;y;b;EFreeze ex] => [[x;y;b;EFreeze ex]]
      | [x;y;b;EVar g] =>
          (case buriKLValue$lookup g fz of
             SOME ex => [[x;y;b;EFreeze ex]] | NONE => [])
      | _ => []
    else []) ++ src_binds_es fz args) /\
 (src_binds fz (ELet x a b) = src_binds fz a ++
   src_binds (case a of EFreeze ex => (x,ex)::src_binds_drop fz x
                       | _ => src_binds_drop fz x) b) /\
 (src_binds fz (ELam x b) = src_binds (src_binds_drop fz x) b) /\
 (src_binds fz (EFreeze b) = src_binds fz b) /\
 (src_binds fz (EType b) = src_binds fz b) /\
 (src_binds fz (EDefun f ps b) =
   src_binds (FILTER (\p. ~buriKLParse$bound ps (FST p)) fz) b) /\
 (src_binds fz (EAnd a b) = src_binds fz a ++ src_binds fz b) /\
 (src_binds fz (EOr a b) = src_binds fz a ++ src_binds fz b) /\
 (src_binds fz (ETrap a b) = src_binds fz a ++ src_binds fz b) /\
 (src_binds fz (EIf c a b) = src_binds fz c ++ src_binds fz a ++ src_binds fz b) /\
 (src_binds fz (ECond cl) = src_binds_cl fz cl) /\
 (src_binds fz (EApp h args) = src_binds fz h ++ src_binds_es fz args) /\
 (src_binds fz _ = []) /\
 (src_binds_cl fz [] = []) /\
 (src_binds_cl fz ((c,b)::xs) =
    src_binds fz c ++ src_binds fz b ++ src_binds_cl fz xs) /\
 (src_binds_es fz [] = []) /\
 (src_binds_es fz (a::xs) = src_binds fz a ++ src_binds_es fz xs)
Termination
 WF_REL_TAC `measure (\z. case z of INL (fz,e) => expr_size e
   | INR (INL (fz,cs)) => expr1_size cs | INR (INR (fz,es)) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition pair_src_pick_def:
 (pair_src_pick fit [] = NONE) /\
 (pair_src_pick fit (a::xs) =
    if fit a then SOME xs else OPTION_MAP (CONS a) (pair_src_pick fit xs))
End

Definition pair_src_def:
 (pair_src D cand [] = 0) /\
 (pair_src D cand ((rb,s)::cs) =
   let ex = (case rb of [_;_;_;e4] => e4 | _ => ENil) in
   let fit = (\a. case a of [x;y;b;_] => bind_site F D [x;y;b;ex] s | _ => F) in
   case pair_src_pick fit cand of
     SOME rest => SUC (pair_src D rest cs)
   | NONE => pair_src D cand cs)
End

Definition bind_src_report_def:
 bind_src_report rows =
   FLAT (MAP (\r.
     let cs = FLAT (MAP (\s. case bind_args s of SOME a => [(a,s)] | NONE => [])
                        (subterms r.r_low)) in
     let sh = src_binds [] r.r_src in
     if cs = [] /\ sh = [] then [] else
     case D_of rows r.r_name of
       SOME D =>
         [((((buriJitNormStage0$show r.r_name,LENGTH cs),LENGTH sh),pair_src D sh cs),
           LENGTH (FILTER (\p. bind_site F D (FST p) (SND p)) cs))]
     | NONE => [((((buriJitNormStage0$show r.r_name,LENGTH cs),LENGTH sh),0),0)]) rows)
End

Definition no_code0_def:
 no_code0 = buriJitMachine$Code buriJitMachine$VNil 0 NONE 0 [] [] [] buriJitMachine$VNil
End

Definition v_def:
 v (s : string) = EVar (buriKLSyntax$of_string s)
End

Definition nm_def:
 nm (s : string) = buriKLSyntax$of_string s
End

Definition not_body_def:
 not_body = EIf (v "V4070") (EBool F) (EBool T)
End

Definition D_not_def:
 D_not = [(nm "not", FUser [nm "V4070"] not_body)]
End

Definition fb_arg_def:
 fb_arg = ECall (nm "=") [ECall (nm "arity") [v "V7092"]; ENum (NInt (~1))]
End

Definition fb_site_def:
 fb_site = ELet (nm "stage0.lower.arg1") fb_arg (ELet (nm "V4070") (v "stage0.lower.arg1") not_body)
End

Definition hds_body_def:
 hds_body = EAnd (ECall (nm "cons?") [v "X"]) (ECall (nm "=") [ECall (nm "hd") [v "X"]; v "B"])
End

Definition D_hds_def:
 D_hds = [(nm "shen.hds=?", FUser [nm "X"; nm "B"] hds_body)]
End

Definition hds_site_def:
 hds_site = ELet (nm "stage0.lower.arg1") (v "V1") (ELet (nm "X") (v "stage0.lower.arg1")
  (EAnd (ECall (nm "cons?") [v "X"]) (ECall (nm "=") [ECall (nm "hd") [v "X"]; ENum (NInt 91)])))
End

Definition vec_body_def:
 vec_body = ECall (nm "address->") [ECall (nm "absvector") [ECall plus_name [v "N"; ENum (NInt 1)]]; ENum (NInt 0); v "N"]
End

Definition D_vec_def:
 D_vec = [(nm "vector", FUser [nm "N"] vec_body)]
End

Definition vec_site_def:
 vec_site = ECall (nm "address->") [ECall (nm "absvector") [ENum (NInt 1)]; ENum (NInt 0); ENum (NInt 0)]
End

Definition when_body_def:
 when_body = EIf (v "C") (EApp (v "K") []) (EBool F)
End

Definition D_when_def:
 D_when = [(nm "when", FUser [nm "C"; nm "K"] when_body)]
End

Definition when_e_def:
 when_e = ECall (nm "g") [v "Z"]
End

Definition when_site_def:
 when_site = ELet (nm "stage0.lower.arg1") (v "T") (ELet (nm "C") (v "stage0.lower.arg1") (EIf (v "C") when_e (EBool F)))
End

Definition unl_body_def:
 unl_body = ECall (nm "<-address") [v "V1901"; ENum (NInt 1)]
End

Definition locked_body_def:
 locked_body = ELet (nm "stage0.lower.arg1") (v "V1900") (ELet (nm "V1901") (v "stage0.lower.arg1") unl_body)
End

Definition D_lock_def:
 D_lock = [(nm "shen.locked?", FUser [nm "V1900"] locked_body); (nm "shen.unlocked?", FUser [nm "V1901"] unl_body)]
End

Definition lock_site_def:
 lock_site = ELet (nm "stage0.lower.arg9") (v "W") (ELet (nm "V1900") (v "stage0.lower.arg9") (ECall (nm "shen.unlocked?") [v "V1900"]))
End


Definition bind_body_def:
 bind_body =
 ELet (nm "W") (ECall (nm "shen.bindv") [v "P1"; v "P2"; v "P3"])
  (ELet (nm "R") (EApp (v "P4") [])
   (EIf (ECall (nm "=") [v "R"; EBool F]) (ECall (nm "shen.unwind") [v "P1"; v "P3"; v "R"]) (v "R")))
End

Definition D_bind_def:
 D_bind =
 [(bind_name, FUser [nm "P1"; nm "P2"; nm "P3"; nm "P4"] bind_body); (do_name, FUser [nm "A"; nm "B"] (v "B"))]
End

Definition bind_e_def:
 bind_e =
 ECall (nm "k") [v "Z"]
End

Definition bind_target_def:
 bind_target e =
 ELet (nm "a1") (v "X") (ELet (nm "a2") (v "Y") (ELet (nm "a3") (v "Bs")
  (ECall do_name [ECall (nm "shen.bindv") [v "a1"; v "a2"; v "a3"];
   ELet (nm "a4") e (EIf (ECall (nm "=") [v "a4"; EBool F]) (ECall (nm "shen.unwind") [v "a1"; v "a3"; v "a4"]) (v "a4"))])))
End

Definition bind_target_shadow_def:
 bind_target_shadow e =
 ELet (nm "a1") (v "X") (ELet (nm "a2") (v "a1") (ELet (nm "a3") (v "Bs")
  (ECall do_name [ECall (nm "shen.bindv") [v "a1"; v "a2"; v "a3"];
   ELet (nm "a4") e (EIf (ECall (nm "=") [v "a4"; EBool F]) (ECall (nm "shen.unwind") [v "a1"; v "a3"; v "a4"]) (v "a4"))])))
End

Definition bind_norm_def:
 bind_norm =
 (XList [XSym "shen.bind!"; (XList [XSym "V2117"; XSym "V2118"; XSym "V2119"; XSym "V2120"]); (XList [XSym "let"; XSym "W2121"; (XList [XSym "let"; XSym
 "stage0.lower.arg1"; (XList [XSym "var"; XSym "V2117"]); (XList [XSym "let"; XSym "stage0.lower.arg2"; (XList [XSym "var"; XSym "V2118"]);
 (XList [XSym "let"; XSym "stage0.lower.arg3"; (XList [XSym "var"; XSym "V2119"]); (XList [XSym "let"; XSym "X"; (XList [XSym "var"; XSym
 "stage0.lower.arg1"]); (XList [XSym "let"; XSym "Value"; (XList [XSym "var"; XSym "stage0.lower.arg2"]); (XList [XSym "let"; XSym
 "Bindings"; (XList [XSym "var"; XSym "stage0.lower.arg3"]); (XList [XSym "let"; XSym "stage0.lower.inlining"; (XList [XSym "const"; XSym
 "shen.bindv"]); (XList [XSym "prim"; XSym "address->"; (XList [(XList [XSym "var"; XSym "Bindings"]); (XList [XSym "prim"; XSym
 "shen-jit.pvar-offset"; (XList [(XList [XSym "var"; XSym "X"])])]); (XList [XSym "var"; XSym "Value"])])])])])])])])])]); (XList [XSym
 "let"; XSym "W2122"; (XList [XSym "apply"; (XList [XSym "var"; XSym "V2120"])]); (XList [XSym "if"; (XList [XSym "prim"; XSym "="; (XList [(XList [XSym
 "var"; XSym "W2122"]); (XList [XSym "const"; XSym "false"])])]); (XList [XSym "let"; XSym "stage0.lower.arg4"; (XList [XSym "var"; XSym
 "V2117"]); (XList [XSym "let"; XSym "stage0.lower.arg5"; (XList [XSym "var"; XSym "V2119"]); (XList [XSym "let"; XSym "stage0.lower.arg6";
 (XList [XSym "var"; XSym "W2122"]); (XList [XSym "let"; XSym "X"; (XList [XSym "var"; XSym "stage0.lower.arg4"]); (XList [XSym "let"; XSym
 "Bindings"; (XList [XSym "var"; XSym "stage0.lower.arg5"]); (XList [XSym "let"; XSym "Compute"; (XList [XSym "var"; XSym
 "stage0.lower.arg6"]); (XList [XSym "let"; XSym "stage0.lower.inlining"; (XList [XSym "const"; XSym "shen.unwind"]); (XList [XSym "do";
 (XList [XSym "prim"; XSym "address->"; (XList [(XList [XSym "var"; XSym "Bindings"]); (XList [XSym "prim"; XSym "shen-jit.pvar-offset"; (XList [(XList
 [XSym "var"; XSym "X"])])]); (XList [XSym "const"; XSym "shen.-null-"])])]); (XList [XSym "var"; XSym "Compute"])])])])])])])])]); (XList
 [XSym "var"; XSym "W2122"])])])])])
End

Definition lrules_site_norm_def:
 lrules_site_norm =
 (XList [XSym "site"; (XList [XSym "V5356"; XSym "V5357"; XSym "V5358"; XSym "V5360"; XSym "W5361"; XSym "W5445"; XSym "W5446"; XSym "W5447"; XSym
 "W5453"; XSym "W5454"]); (XList [XSym "let"; XSym "stage0.lower.arg152"; (XList [XSym "var"; XSym "W5447"]); (XList [XSym "let"; XSym
 "stage0.lower.arg153"; (XList [XSym "prim"; XSym "cons"; (XList [(XList [XSym "var"; XSym "W5453"]); (XList [XSym "var"; XSym "W5454"])])]);
 (XList [XSym "let"; XSym "stage0.lower.arg154"; (XList [XSym "var"; XSym "V5357"]); (XList [XSym "do"; (XList [XSym "let"; XSym
 "stage0.lower.arg156"; (XList [XSym "var"; XSym "stage0.lower.arg152"]); (XList [XSym "let"; XSym "stage0.lower.arg157"; (XList [XSym
 "var"; XSym "stage0.lower.arg153"]); (XList [XSym "let"; XSym "stage0.lower.arg158"; (XList [XSym "var"; XSym
 "stage0.lower.arg154"]); (XList [XSym "let"; XSym "X"; (XList [XSym "var"; XSym "stage0.lower.arg156"]); (XList [XSym "let"; XSym "Value";
 (XList [XSym "var"; XSym "stage0.lower.arg157"]); (XList [XSym "let"; XSym "Bindings"; (XList [XSym "var"; XSym "stage0.lower.arg158"]);
 (XList [XSym "let"; XSym "stage0.lower.inlining"; (XList [XSym "const"; XSym "shen.bindv"]); (XList [XSym "prim"; XSym "address->"; (XList [(XList
 [XSym "var"; XSym "Bindings"]); (XList [XSym "prim"; XSym "shen-jit.pvar-offset"; (XList [(XList [XSym "var"; XSym "X"])])]); (XList [XSym "var";
 XSym "Value"])])])])])])])])])]); (XList [XSym "let"; XSym "stage0.lower.arg155"; (XList [XSym "let"; XSym "Z5449"; (XList [XSym "var"; XSym
 "W5453"]); (XList [XSym "let"; XSym "Z5450"; (XList [XSym "var"; XSym "W5454"]); (XList [XSym "do"; (XList [XSym "let"; XSym
 "stage0.lower.inlining"; (XList [XSym "const"; XSym "shen.incinfs"]); (XList [XSym "prim"; XSym "set"; (XList [(XList [XSym "const"; XSym
 "shen.*infs*"]); (XList [XSym "prim"; XSym "+"; (XList [(XList [XSym "const"; (XInt (1))]); (XList [XSym "prim"; XSym "value"; (XList [(XList [XSym
 "const"; XSym "shen.*infs*"])])])])])])])]); (XList [XSym "let"; XSym "stage0.lower.arg145"; (XList [XSym "var"; XSym "Z5449"]); (XList
 [XSym "let"; XSym "stage0.lower.arg146"; (XList [XSym "var"; XSym "W5445"]); (XList [XSym "let"; XSym "stage0.lower.arg147"; (XList [XSym
 "var"; XSym "V5357"]); (XList [XSym "let"; XSym "stage0.lower.arg148"; (XList [XSym "var"; XSym "V5358"]); (XList [XSym "let"; XSym
 "stage0.lower.arg149"; (XList [XSym "var"; XSym "W5361"]); (XList [XSym "let"; XSym "stage0.lower.arg150"; (XList [XSym "freeze"; (XList [XSym
 "call"; XSym "shen.l-rules"; (XList [(XList [XSym "var"; XSym "W5446"]); (XList [XSym "var"; XSym "Z5450"]); (XList [XSym "var"; XSym "V5356"]);
 (XList [XSym "var"; XSym "V5357"]); (XList [XSym "var"; XSym "V5358"]); (XList [XSym "var"; XSym "W5361"]); (XList [XSym "var"; XSym
 "V5360"])])])]); (XList [XSym "let"; XSym "V2236"; (XList [XSym "var"; XSym "stage0.lower.arg145"]); (XList [XSym "let"; XSym "V2237"; (XList
 [XSym "var"; XSym "stage0.lower.arg146"]); (XList [XSym "let"; XSym "V2238"; (XList [XSym "var"; XSym "stage0.lower.arg147"]); (XList [XSym
 "let"; XSym "V2239"; (XList [XSym "var"; XSym "stage0.lower.arg148"]); (XList [XSym "let"; XSym "V2240"; (XList [XSym "var"; XSym
 "stage0.lower.arg149"]); (XList [XSym "let"; XSym "V2241"; (XList [XSym "var"; XSym "stage0.lower.arg150"]); (XList [XSym "let"; XSym
 "stage0.lower.inlining"; (XList [XSym "const"; XSym "bind"]); (XList [XSym "call"; XSym "shen.bind!"; (XList [(XList [XSym "var"; XSym
 "V2236"]); (XList [XSym "var"; XSym "V2237"]); (XList [XSym "var"; XSym "V2238"]); (XList [XSym "var"; XSym
 "V2241"])])])])])])])])])])])])])])])])])])]); (XList [XSym "if"; (XList [XSym "prim"; XSym "="; (XList [(XList [XSym "var"; XSym
 "stage0.lower.arg155"]); (XList [XSym "const"; XSym "false"])])]); (XList [XSym "let"; XSym "stage0.lower.arg159"; (XList [XSym "var";
 XSym "stage0.lower.arg152"]); (XList [XSym "let"; XSym "stage0.lower.arg160"; (XList [XSym "var"; XSym "stage0.lower.arg154"]); (XList
 [XSym "let"; XSym "stage0.lower.arg161"; (XList [XSym "var"; XSym "stage0.lower.arg155"]); (XList [XSym "let"; XSym "X"; (XList [XSym "var";
 XSym "stage0.lower.arg159"]); (XList [XSym "let"; XSym "Bindings"; (XList [XSym "var"; XSym "stage0.lower.arg160"]); (XList [XSym "let"; XSym
 "Compute"; (XList [XSym "var"; XSym "stage0.lower.arg161"]); (XList [XSym "let"; XSym "stage0.lower.inlining"; (XList [XSym "const"; XSym
 "shen.unwind"]); (XList [XSym "do"; (XList [XSym "prim"; XSym "address->"; (XList [(XList [XSym "var"; XSym "Bindings"]); (XList [XSym "prim"; XSym
 "shen-jit.pvar-offset"; (XList [(XList [XSym "var"; XSym "X"])])]); (XList [XSym "const"; XSym "shen.-null-"])])]); (XList [XSym "var"; XSym
 "Compute"])])])])])])])])]); (XList [XSym "var"; XSym "stage0.lower.arg155"])])])])])])])])
End


Definition bind_real_def:
 bind_real =
   case decode_entry bind_norm of
     SOME ((_,ps),n) => OPTION_MAP (\e. (ps,e)) (erase ps n)
   | NONE => NONE
End

Definition lrules_site_def:
 lrules_site =
   case decode_entry lrules_site_norm of
     SOME ((_,ps),n) => erase ps n
   | NONE => NONE
End

Definition lrules_D_def:
 lrules_D =
   case bind_real of
     SOME (ps,eB) => [(bind_name,FUser ps eB); (do_name,FUser [nm "A";nm "B"] (v "B"))]
   | NONE => []
End

Definition lrules_src_def:
 lrules_src x =
   [v x; ECall (nm "cons") [v "W5453";v "W5454"]; v "V5357"; EFreeze ENil]
End

Definition not_row_def:
 not_row = <| r_name := nm "not"; r_params := [nm "V4070"]; r_src := ENil;
              r_nf := NConst buriKLValue$VNil; r_low := not_body; r_code := no_code0 |>
End

Definition fb_nf_def:
 fb_nf =
   NLet (nm "stage0.lower.arg1") (NVar (nm "V7092"))
     (NLet (nm "V4070") (NVar (nm "stage0.lower.arg1"))
       (NLet stage0_inlining_name (NConst (buriKLValue$VSym (nm "not")))
         (NIf (NVar (nm "V4070")) (NConst (buriKLValue$VBool F)) (NConst (buriKLValue$VBool T)))))
End

Definition no_code_def:
 no_code = no_code0
End

Definition D_hid_def:
 D_hid = [(nm "h", FUser [nm "K"] (ELet (nm "Y") (ENum (NInt 1)) (EApp (v "K") [])))]
End

Definition ppf_form_def:
 ppf_form = XList [XSym "defun"; XSym "shen.partial-parse-failure?"; XList [XSym "V127"];
 XList [XSym "cons?"; XList [XSym "shen.in->"; XSym "V127"]]]
End

Definition ppf_norm_def:
 ppf_norm = XList [XSym "shen.partial-parse-failure?"; XList [XSym "V127"];
 XList [XSym "prim"; XSym "cons?"; XList [XList [XSym "let"; XSym "stage0.lower.arg1"; XList [XSym "var"; XSym "V127"];
  XList [XSym "let"; XSym "V393"; XList [XSym "var"; XSym "stage0.lower.arg1"];
   XList [XSym "let"; XSym "stage0.lower.inlining"; XList [XSym "const"; XSym "shen.in->"];
    XList [XSym "prim"; XSym "hd"; XList [XList [XSym "var"; XSym "V393"]]]]]]]]]
End

Definition ppf_low_def:
 ppf_low =
   case decode_entry ppf_norm of
     SOME ((_,ps),n) => erase ps n
   | NONE => NONE
End

Definition ppf_src_def:
 ppf_src =
   case parse [] (to_value ppf_form) of
     SOME (EDefun _ _ b) => SOME b
   | _ => NONE
End
(* Comp_m and its five siblings quantify over derivations.
   Their combined scheme also remains open for translation. *)
val goals = [
("D_compiled'_spec", “D_compiled'_spec_statement”),
 ("D_compiled'_D_compiled", “!D cs. D_compiled' D cs = T ==> buriJitKRef$D_compiled D cs = T”),
("sfx_refl", ``!r. sfx r r``),
 ("sfx_trans", ``!a b d. sfx a b ==> sfx b d ==> sfx a d``),
 ("sfx_cons_r", ``!a x b. sfx a (x::b) ==> sfx a b``),
 ("sfx_incl", ``!a b. sfx a b ==> !x. MEM x b ==> MEM x a``),
 ("sfx_cons_l", ``!a x b. sfx a b ==> sfx (x::a) b``),
 ("sfx_app_l", ``!q b. sfx (q ++ b) b``),
 ("Comp_sfx", ``!c.
    ((!g top e d r r'. Comp c g top e d r r' ==> sfx r r') /\
    (!g top e l r r'. CompT c g top e l r r' ==> sfx r r') /\
    (!g top e opnd top2 r r'. CompOp c g top e opnd top2 r r' ==> sfx r r') /\
    (!g top es os r r'. CompOps c g top es os r r' ==> sfx r r') /\
    (!g s es r r'. CompW c g s es r r' ==> sfx r r') /\
    (!g s tt es ms r r'. CompTA c g s tt es ms r r' ==> sfx r r'))``),
("op_const_lit", ``!c g top e opnd top2 r r'. CompOp c g top e opnd top2 r r' ==>
   !k. opnd = OConst k ==> is_lit e = T``),
 ("ops_safe_lit", ``!c g top es os r r'. CompOps c g top es os r r' ==>
   EXISTS (eq_safe_op c) os = T ==> EXISTS is_lit es = T``),
 ("has_call_of", ``!c f n i. MEM i (code_ins c) ==> is_call_to f n i = T ==> has_call c f n = T``),
 ("is_call_to_call", ``!f n i d a. call_instr i d a (lower_sym f) n ==> is_call_to f n i = T``),
 ("is_call_to_tail", ``!f n i a. tail_instr i a (lower_sym f) n ==> is_call_to f n i = T``),
 ("lit_cblk", ``!c e v. buriJitLowerRel$lit_val e = SOME v ==> cblk_of c e = []``),
 ("prim_gate_ok", ``!f p q args. buriJitLowerRel$prim_of_name f = SOME p ==>
   buriJitLowerRel$pmap p = SOME q ==> LENGTH args = buriKLSyntax$prim_arity p ==>
   args <> [] ==> (q = buriJitMachine$PEq ==> EXISTS is_lit args = T) ==> prim_gate f args = []``),
 ("cblk_of_Comp", ``!c.
   (!g top e dst r r'. Comp c g top e dst r r' ==>
     (!x. MEM x r ==> MEM x (code_ins c)) ==> cblk_of c e = []) /\
   (!g top e l r r'. CompT c g top e l r r' ==>
     (!x. MEM x r ==> MEM x (code_ins c)) ==> cblk_of c e = []) /\
   (!g top e opnd top2 r r'. CompOp c g top e opnd top2 r r' ==>
     (!x. MEM x r ==> MEM x (code_ins c)) ==> cblk_of c e = []) /\
   (!g top es os r r'. CompOps c g top es os r r' ==>
     (!x. MEM x r ==> MEM x (code_ins c)) ==> FLAT (MAP (cblk_of c) es) = []) /\
   (!g s es r r'. CompW c g s es r r' ==>
     (!x. MEM x r ==> MEM x (code_ins c)) ==> FLAT (MAP (cblk_of c) es) = []) /\
   (!g s t es ms r r'. CompTA c g s t es ms r r' ==>
     (!x. MEM x r ==> MEM x (code_ins c)) ==> FLAT (MAP (cblk_of c) es) = [])``),
("cblk_CompFn", ``!c ps b. CompFn c ps b ==> cblk_of c b = []``),
 ("cblk_reject", ``!c ps b. cblk_of c b <> [] ==> check_fn c ps b = F``),
 ("D_why_spec", ``!D cs. (D_compiled' D cs = T <=> D_why D cs = [])``),
 ("dedup_nodup", ``!l. ALL_DISTINCT (dedup l)``),
 ("D_low_keys", ``!rows ns d. D_low rows ns = SOME d ==> MAP FST d = ns``),
 ("D_low_found", ``!rows ns d f. D_low rows ns = SOME d ==>
    MEM f (MAP FST d) ==> MEM f (MAP (\r. r.r_name) rows)``),
 ("D_of_nodup", ``!rows f D. D_of rows f = SOME D ==> ALL_DISTINCT (MAP FST D)``),
 ("D_of_wf", ``!sealed rows f D.
    (!x. MEM x (MAP (\r. r.r_name) rows) ==> MEM x sealed) ==>
    D_of rows f = SOME D ==> buriJitKRef$D_wf sealed D``),
("cons_name_prim", ``buriJitLowerRel$prim_of_name buriJitNorm$cons_name = SOME buriKLSyntax$PCons``),
 ("D_cons_prim_of_Com", ``!s m. buriJitLowerStep$Com s m ==> D_cons_prim s``),
 ("port_used_unify", ``port_used (NCall unify_bang_name [NVar (buriKLSyntax$of_string "X")]) =
   [unify_name; unify_bang_name]``),
 ("port_used_deref", ``port_used (NIf (NCall deref_eq_name [])
    (NConst (buriKLValue$VSym (buriKLSyntax$of_string "a")))
    (NVar (buriKLSyntax$of_string "b"))) = [deref_eq_name]``),
 ("port_used_none", ``port_used (NCall (buriKLSyntax$of_string "shen.bindv") []) = []``),
 ("aeq_rename", ``aeq []
    (ELet (buriKLSyntax$of_string "x") (ENum (NInt 1)) (EVar (buriKLSyntax$of_string "x")))
    (ELet (buriKLSyntax$of_string "y") (ENum (NInt 1)) (EVar (buriKLSyntax$of_string "y"))) = T``),
 ("aeq_free_swap", ``aeq []
    (ECall (buriKLSyntax$of_string "f") [EVar (buriKLSyntax$of_string "a"); EVar (buriKLSyntax$of_string "b")])
    (ECall (buriKLSyntax$of_string "f") [EVar (buriKLSyntax$of_string "b"); EVar (buriKLSyntax$of_string "a")]) = F``),
 ("aeq_var_sym", ``aeq [] (EVar (buriKLSyntax$of_string "a")) (ESym (buriKLSyntax$of_string "a")) = F``),
("aeq_capture", ``aeq [] (ELam (nm "x") (ECall (nm "f") [v "x"; v "y"])) (ELam (nm "y") (ECall (nm "f") [v "y"; v "y"])) = F``),
 ("aeq_shadow", ``aeq [] (ELam (nm "x") (ELam (nm "x") (v "x"))) (ELam (nm "a") (ELam (nm "b") (v "b"))) = T``),
 ("aeq_shadow_wrong", ``aeq [] (ELam (nm "x") (ELam (nm "x") (v "x"))) (ELam (nm "a") (ELam (nm "b") (v "a"))) = F``),
 ("aeq_id_key", ``aeq [] (ELam (nm "x") (v "x")) (ELam buriKLPort$id_key (EVar buriKLPort$id_key)) = F``),
 ("site_fbound", ``inl_site F F D_not (nm "not") [fb_arg] fb_site = T``),
 ("site_fbound_wrong", ``inl_site F F D_not (nm "not") [fb_arg]
 (ELet (nm "stage0.lower.arg1") fb_arg (ELet (nm "V4070") (v "V7092") not_body)) = F``),
 ("site_hds", ``inl_site F F D_hds (nm "shen.hds=?") [v "V1"; ENum (NInt 91)] hds_site = T``),
 ("site_hds_wrong_int", ``inl_site F F D_hds (nm "shen.hds=?") [v "V1"; ENum (NInt 92)] hds_site = F``),
("site_vector_fold", ``inl_site T F D_vec (nm "vector") [ENum (NInt 0)] vec_site = T``),
 ("site_vector_nofold", ``inl_site F F D_vec (nm "vector") [ENum (NInt 0)] vec_site = F``),
 ("site_when", ``inl_site F F D_when (nm "when") [v "T"; EFreeze when_e] when_site = T``),
 ("site_when_capture", ``inl_site F F D_when (nm "when") [v "T"; EFreeze (ECall (nm "g") [v "C"])]
 (ELet (nm "stage0.lower.arg1") (v "T") (ELet (nm "C") (v "stage0.lower.arg1") (EIf (v "C") (ECall (nm "g") [v "C"]) (EBool F)))) = F``),
 ("site_cut", ``inl_site F F D_lock (nm "shen.locked?") [v "W"] lock_site = T``),
 ("site_cut_needs_D", ``inl_site F F [(nm "shen.locked?", FUser [nm "V1900"] locked_body)] (nm "shen.locked?") [v "W"] lock_site = F``),
 ("site_bind", ``bind_site F D_bind [v "X"; v "Y"; v "Bs"; EFreeze bind_e] (bind_target bind_e) = T``),
 ("site_bind_capture", ``bind_site F D_bind [v "X"; v "Y"; v "Bs"; EFreeze (v "a2")] (bind_target (v "a2")) = F``),
("site_bind_fresh", ``bind_site F D_bind [v "X"; v "a1"; v "Bs"; EFreeze bind_e] (bind_target_shadow bind_e) = F``),
 ("bind_real_inlined", ``OPTION_MAP (\p. EXISTS (\f. buriKLSyntax$text_eqb f bindv_name \/ buriKLSyntax$text_eqb f unwind_name) (buriJitFrontD$calls (SND p))) bind_real = SOME F``),
 ("site_bind_real", ``(case (bind_real,lrules_site) of
    (SOME (ps,eB),SOME e) =>
      (case bind_args e of
         SOME a => bind_site F [(bind_name,FUser ps eB); (buriJitNorm$do_name,FUser [nm "A"; nm "B"] (v "B"))] a e
       | NONE => F)
  | _ => F) = T``),
 ("pair_src_lrules", ``(case lrules_site of
    SOME e => (case bind_args e of SOME a => pair_src lrules_D [lrules_src "W5447"] [(a,e)] | NONE => 0)
  | NONE => 0) = 1``),
 ("pair_src_lrules_wrong", ``(case lrules_site of
    SOME e => (case bind_args e of SOME a => pair_src lrules_D [lrules_src "W5446"] [(a,e)] | NONE => 1)
  | NONE => 1) = 0``),
 ("class_fbound", ``site_class D_not (nm "not") 1 (SOME fb_site) = IAlpha``),
 ("class_hds", ``site_class D_hds (nm "shen.hds=?") 1 (SOME hds_site) = IInt``),
 ("class_when", ``site_class D_when (nm "when") 1 (SOME when_site) = IThaw``),
("class_cut", ``site_class D_lock (nm "shen.locked?") 1 (SOME lock_site) = ICut``),
 ("class_vector", ``site_class D_vec (nm "vector") 0 (SOME vec_site) = IFold``),
 ("isites_fbound", ``MAP (\((f,m),oe). (m, OPTION_MAP (\e. expr_eqb e
    (ELet (nm "stage0.lower.arg1") (v "V7092")
      (ELet (nm "V4070") (v "stage0.lower.arg1") not_body))) oe))
    (isites [not_row] [nm "V7092"] [] fb_nf) = [(1,SOME T)]``),
 ("cblk_thaw", ``cblk_of no_code (EApp (v "K") []) = [KApp]``),
 ("cblk_eq_vars", ``cblk_of no_code (ECall (nm "=") [v "X"; v "Y"]) = [KEq]``),
 ("cblk_eq_lit", ``cblk_of no_code (ECall (nm "=") [v "X"; EType (ESym (nm "a"))]) = []``),
 ("cblk_do", ``cblk_of no_code (ECall do_name [v "X"; v "Y"]) = [KCall do_name 2]``),
 ("cblk_cond_true", ``cblk_of no_code (ECond [(EBool T,v "X"); (v "Y",EApp (v "K") [])]) = []``),
("site_frozen_hidden", ``
   inl_site F F D_hid (nm "h") [EFreeze (v "Y")]
     (ELet (nm "Y") (ENum (NInt 1)) (v "Y")) = F``),
 ("site_frozen_visible", ``
   inl_site F F D_hid (nm "h") [EFreeze (v "Z")]
     (ELet (nm "Y") (ENum (NInt 1)) (v "Z")) = T``),
 ("fresh_ok_lowered_fails", ``
   OPTION_MAP (\e. buriJitKRef$fresh_ok buriJitKRef$ns_stage0 [e]) ppf_low = SOME F /\
   OPTION_MAP (\e. buriJitKRef$fresh_ok buriJitKRef$ns_stage0 [e]) ppf_src = SOME T``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = 0
 then print ("BURI_GOAL JitFrontD.JitFrontD." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitFrontD.JitFrontD." goals;
val _ = export_theory();
