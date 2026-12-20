open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriJitBytecodeTheory buriJitMachineTheory
     buriJitFloatTheory buriJitDisplayTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitLowerCheck";

Definition vrb_def:
 (vrb (VNum (NInt z)) (VFix y) = (z = y)) /\
 (vrb (VNum (NFloat b)) (VReal c) = (b = c)) /\
 (vrb (buriKLValue$VSym s) (buriJitMachine$VSym p) = (lower_sym s = p)) /\
 (vrb (buriKLValue$VBool b) (buriJitMachine$VBool c) = (b = c)) /\
 (vrb (buriKLValue$VStr txt) (buriJitMachine$VStr u) =
    (MAP binary_of_num txt = u /\ LENGTH txt = LENGTH u)) /\
 (vrb buriKLValue$VNil buriJitMachine$VNil = T) /\
 (vrb (VCons a d) (VPair a' d') = (vrb a a' /\ vrb d d')) /\
 (vrb _ _ = F)
End
Definition find_k_def:
 (find_k [] v (i:num) = NONE) /\
 (find_k (w::cs) v i = if vrb v w then SOME i else find_k cs v (SUC i))
End
Definition o_eqb_def:
 o_eqb (a:operand) b = (a = b)
End
Definition os_eqb_def:
 os_eqb (a:operand list) b = (a = b)
End
Definition q_eqb_def:
 q_eqb a b = (a = b /\ MEM a [buriJitMachine$PAdd; buriJitMachine$PSub;
   buriJitMachine$PMul; buriJitMachine$PGt; buriJitMachine$PLt; buriJitMachine$PGe;
   buriJitMachine$PLe; buriJitMachine$PCons; buriJitMachine$PHd; buriJitMachine$PTl;
   PConsp; PNumberp; PStringp; PRaiseCond; PEq])
End
Definition is_bool_def:
 is_bool w b = (w = SOME (buriJitMachine$VBool b))
End
Definition vars_def:
 (vars (EVar x) = [x]) /\
 (vars (ELet x a b) = vars a ++ vars b) /\
 (vars (EAnd a b) = vars a ++ vars b) /\
 (vars (EOr a b) = vars a ++ vars b) /\
 (vars (ETrap a b) = vars a ++ vars b) /\
 (vars (EIf c a b) = vars c ++ vars a ++ vars b) /\
 (vars (ECond cl) = vars_cl cl) /\
 (vars (EType a) = vars a) /\
 (vars (ELam x a) = vars a) /\
 (vars (EFreeze a) = vars a) /\
 (vars (EDefun f ps a) = vars a) /\
 (vars (EApp h args) = vars h ++ vars_es args) /\
 (vars (ECall f args) = vars_es args) /\
 (vars _ = []) /\
 (vars_cl [] = []) /\
 (vars_cl ((c,b)::cs) = vars c ++ vars b ++ vars_cl cs) /\
 (vars_es [] = []) /\
 (vars_es (a::es) = vars a ++ vars_es es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End
Definition reads_def:
 reads (g:env) es s = EXISTS (\x. slot_is (lookup x g) s) (FLAT (MAP vars es))
End
Definition is_tailcall_def:
 is_tailcall i f n <=>
   case i of
     ITail a g m => a = 0 /\ f = g /\ n = m
   | ITailSealed a g m => a = 0 /\ f = g /\ n = m
   | _ => F
End
Definition is_call_def:
 is_call i d a f n <=>
   case i of
     ICall dst arg g m => d = dst /\ a = arg /\ f = g /\ n = m
   | ICallSealed dst arg g m => d = dst /\ a = arg /\ f = g /\ n = m
   | _ => F
End
Definition moves_prefix_def:
 (moves_prefix [] r = SOME r) /\
 (moves_prefix ((s,t)::ms) (IMove d u::r) =
   if s = d /\ t = u then moves_prefix ms r else NONE) /\
 (moves_prefix _ _ = NONE)
End
Definition lbl_ok_def:
 lbl_ok c l (r:instr list) = case lbl c l of
   SOME r' => LENGTH r' = LENGTH r | NONE => F
End
Definition chain_head_def:
 chain_head c d p args =
 if 2 + code_arity c <= d then
   (case (p,args) of
    (buriKLSyntax$PCons,[a; ECall f2 a2]) =>
      (case (lit_val a, prim_of_name f2) of
         (SOME v,SOME buriKLSyntax$PCons) => SOME (v,ECall f2 a2)
       | _ => NONE)
   | _ => NONE)
 else NONE
End
Definition konst_vr_def:
 konst_vr c v k = case konst c k of SOME w => vrb v w | NONE => F
End
Definition chain_tail_def:
 chain_tail c d v r = case r of
   IPrim d' q [OConst k; OSlot d2]::r' =>
     if d = d' /\ d = d2 /\ q_eqb buriJitMachine$PCons q /\ konst_vr c v k
     then SOME r' else NONE
 | _ => NONE
End

Definition chk_def:
 (chk c 0 g top e dst r = NONE) /\
 (chk c (SUC n) g top e dst r =
 (case e of
   EType a => chk c n g top a dst r
 | ELet x a b => (case a of
     EVar y => (case lookup y g of
       SOME s => chk c n ((x, s) :: g) top b dst r
     | NONE => (case chk c n g (top + 1) a (DSlot top) r of
         SOME r1 => chk c n ((x, top) :: g) (top + 1) b dst r1 | NONE => NONE))
   | _ => (case chk c n g (top + 1) a (DSlot top) r of
       SOME r1 => chk c n ((x, top) :: g) (top + 1) b dst r1 | NONE => NONE))
 | EIf t a b => (case chkT c n g top t r of
     NONE => NONE
   | SOME (l, r1) => (case dst of
       DSlot d => (case chk c n g top a dst r1 of
         SOME (IJump e0 :: ILabel l' :: r3) =>
         if l = l' /\ lbl_ok c l r3 then (case chk c n g top b dst r3 of
             SOME (ILabel e0' :: r') => if e0 = e0' /\ lbl_ok c e0 r' then SOME r' else NONE
           | _ => NONE) else NONE
       | _ => NONE)
     | DRet => (case chk c n g top a dst r1 of
         SOME (ILabel l' :: r3) => if l = l' /\ lbl_ok c l r3 then chk c n g top b dst r3 else NONE
       | _ => NONE)))
 | ECond [] => (case (dst, r) of
     (DSlot d, IPrim d' q [] :: r') => if d = d' /\ q_eqb PRaiseCond q then SOME r' else NONE
   | (DRet, _) => (case chkOp c n g top e r of
       SOME (opnd, _, IReturn opnd' :: r') => if o_eqb opnd opnd' then SOME r' else NONE | _ => NONE)
   | (_, _) => NONE)
 | ECond ((EBool T, x) :: _) => chk c n g top x dst r
 | ECond ((t, a) :: rest) => (case chkT c n g top t r of
     NONE => NONE
   | SOME (l, r1) => (case dst of
       DSlot d => (case chk c n g top a dst r1 of
         SOME (IJump e0 :: ILabel l' :: r3) =>
         if l = l' /\ lbl_ok c l r3 then (case chk c n g top (ECond rest) dst r3 of
             SOME (ILabel e0' :: r') => if e0 = e0' /\ lbl_ok c e0 r' then SOME r' else NONE
           | _ => NONE) else NONE
       | _ => NONE)
     | DRet => (case chk c n g top a dst r1 of
         SOME (ILabel l' :: r3) => if l = l' /\ lbl_ok c l r3 then chk c n g top (ECond rest) dst r3 else NONE
       | _ => NONE)))
 | ECall f args => (case prim_of_name f of
     SOME p => (case (pmap p, dst) of
       (SOME q, DSlot d) => (case chain_head c d p args of
         SOME (v, e2) => (case chk c n g top e2 (DSlot d) r of
           SOME r1 => chain_tail c d v r1 | NONE => NONE)
       | NONE =>
       if LENGTH args = prim_arity p /\ LENGTH args <> 0 then
         (case chkOps c n g top args r of
           SOME (ops, IPrim d' q' ops' :: r') =>
           if d = d' /\ q_eqb q q' /\ os_eqb ops ops' /\ pguard c q ops then SOME r' else NONE
         | _ => NONE)
       else NONE)
     | (SOME _, DRet) => (case chkOp c n g top e r of
         SOME (opnd, _, IReturn opnd' :: r') => if o_eqb opnd opnd' then SOME r' else NONE | _ => NONE)
     | (NONE, _) => NONE)
   | NONE => let k = (LENGTH args) in (case dst of
       DSlot d => (case chkW c n g (top + 2) args r of
         SOME (i :: r') => if is_call i d top (lower_sym f) k then SOME r' else NONE
       | _ => NONE)
     | DRet => let t = MAX top (k + 2) in (case chkTA c n g 2 t args [] r of
         SOME (i :: r') => if is_tailcall i (lower_sym f) k then SOME r' else NONE
       | _ => NONE)))
 | _ => (case dst of
     DRet => (case chkOp c n g top e r of
       SOME (opnd, _, IReturn opnd' :: r') => if o_eqb opnd opnd' then SOME r' else NONE | _ => NONE)
   | DSlot d => (case e of
       EVar x => (case lookup x g of
         SOME s => if s = d then SOME r else (case r of
           IMove d' s' :: r' => if d = d' /\ s = s' then SOME r' else NONE | _ => NONE)
       | NONE => NONE)
     | EAnd x y => (case chkT c n g top x r of
         SOME (l1, r1) => (case chkT c n g top y r1 of
           SOME (l, IConst d1 kt :: IJump e0 :: ILabel l' :: IConst d2 kf :: ILabel e0' :: r') =>
           if l1 = l /\ d = d1 /\ d = d2 /\ l = l' /\ e0 = e0' /\ is_bool (konst c kt) T
              /\ is_bool (konst c kf) F /\ lbl_ok c l (IConst d2 kf :: ILabel e0' :: r') /\ lbl_ok c e0 r'
           then SOME r' else NONE
         | _ => NONE)
       | NONE => NONE)
     | EOr x y => (case chkT c n g top x r of
         SOME (nx, IJump th :: ILabel nx' :: r2) =>
         if nx = nx' /\ lbl_ok c nx r2 then (case chkT c n g top y r2 of
             SOME (l, ILabel th' :: IConst d1 kt :: IJump e0 :: ILabel l' :: IConst d2 kf :: ILabel e0' :: r') =>
             if th = th' /\ d = d1 /\ d = d2 /\ l = l' /\ e0 = e0' /\ is_bool (konst c kt) T
                /\ is_bool (konst c kf) F /\ lbl_ok c th (IConst d1 kt :: IJump e0 :: ILabel l' :: IConst d2 kf :: ILabel e0' :: r')
                /\ lbl_ok c l (IConst d2 kf :: ILabel e0' :: r') /\ lbl_ok c e0 r'
             then SOME r' else NONE
           | _ => NONE) else NONE
       | _ => NONE)
     | _ => (case (lit_val e, r) of
         (SOME v, IConst d' k :: r') => (case konst c k of
           SOME w => if d = d' /\ vrb v w then SOME r' else NONE | NONE => NONE)
       | (_, _) => NONE)))))
/\
 (chkT c 0 g top e r = NONE) /\
 (chkT c (SUC n) g top e r =
 (case e of
   EType a => chkT c n g top a r
 | EAnd x y => (case chkT c n g top x r of
     SOME (l1, r1) => (case chkT c n g top y r1 of
       SOME (l2, r2) => if l1 = l2 then SOME (l2, r2) else NONE | NONE => NONE)
   | NONE => NONE)
 | EOr x y => (case chkT c n g top x r of
     SOME (nx, IJump th :: ILabel nx' :: r2) =>
     if nx = nx' /\ lbl_ok c nx r2 then (case chkT c n g top y r2 of
         SOME (l, ILabel th' :: r') => if th = th' /\ lbl_ok c th r' then SOME (l, r') else NONE
       | _ => NONE) else NONE
   | _ => NONE)
 | ELet x a b => (case a of
     EVar y => (case lookup y g of
       SOME s => chkT c n ((x, s) :: g) top b r
     | NONE => (case chk c n g (top + 1) a (DSlot top) r of
         SOME r1 => chkT c n ((x, top) :: g) (top + 1) b r1 | NONE => NONE))
   | _ => (case chk c n g (top + 1) a (DSlot top) r of
       SOME r1 => chkT c n ((x, top) :: g) (top + 1) b r1 | NONE => NONE))
 | _ => (case chkOp c n g top e r of
     SOME (opnd, _, IJumpIfFalse opnd' l :: r') => if o_eqb opnd opnd' then SOME (l, r') else NONE
   | _ => NONE)))
/\
 (chkOp c 0 g top e r = NONE) /\
 (chkOp c (SUC n) g top e r =
 (case e of
   EType a => chkOp c n g top a r
 | EVar x => (case lookup x g of
     SOME s => if s < top then SOME (OSlot s, top, r) else NONE
   | NONE => NONE)
 | _ => (case lit_val e of
     SOME v => (case find_k (code_consts c) v 0 of SOME k => SOME (OConst k, top, r) | NONE => NONE)
   | NONE => (case chk c n g (top + 1) e (DSlot top) r of
       SOME r1 => SOME (OSlot top, top + 1, r1) | NONE => NONE))))
/\
 (chkOps c 0 g top es r = NONE) /\
 (chkOps c (SUC n) g top es r =
 (case es of
   [] => SOME ([], r)
 | e :: es => (case chkOp c n g top e r of
     SOME (opnd, top2, r1) => (case chkOps c n g top2 es r1 of
       SOME (os, r') => SOME (opnd :: os, r') | NONE => NONE)
   | NONE => NONE)))
/\
 (chkW c 0 g s es r = NONE) /\
 (chkW c (SUC n) g s es r =
 (case es of
   [] => SOME r
 | e :: es => (case chk c n g (s + 1) e (DSlot s) r of
     SOME r1 => chkW c n g (s + 1) es r1 | NONE => NONE)))
/\
 (chkTA c 0 g s t es ms r = NONE) /\
 (chkTA c (SUC n) g s t es ms r =
 (case es of
   [] => moves_prefix ms r
 | e :: es =>
   let other =
     if reads g es s then (case chk c n g (t + 1) e (DSlot t) r of
         SOME r1 => chkTA c n g (s + 1) (t + 1) es ((s, t) :: ms) r1 | NONE => NONE)
     else (case chk c n g t e (DSlot s) r of
         SOME r1 => chkTA c n (kill s g) (s + 1) t es ms r1 | NONE => NONE) in
   (case e of
     EVar x => (case lookup x g of
       SOME u => if u = s then chkTA c n g (s + 1) t es ms r else other
     | NONE => other)
   | _ => other)))
Termination
 WF_REL_TAC `measure (\z. case z of
    INL x => FST (SND x)
  | INR (INL x) => FST (SND x)
  | INR (INR (INL x)) => FST (SND x)
  | INR (INR (INR (INL x))) => FST (SND x)
  | INR (INR (INR (INR (INL x)))) => FST (SND x)
  | INR (INR (INR (INR (INR x)))) => FST (SND x))` >>
 simp []
End

Definition suffix_def:
 suffix c r = ?p. ins c = p ++ r
End
Definition fuel_def:
 fuel = (4096:num)
End
Definition check_fn_def:
 check_fn c ps b = IS_SOME (chk c fuel (bind ps 2) (2 + LENGTH ps) b DRet (code_ins c))
End

val goals = [
 ("text_eqb_eq'", ``!t u. buriKLSyntax$text_eqb t u = T ==> LENGTH t = LENGTH u ==> t = u``),
 ("vrb_sound", ``!v w. vrb v w = T ==> VR v w``),
 ("find_k_sound", ``!cs v i k. find_k cs v i = SOME k ==>
   ?w. nth_opt cs (k - i) = SOME w /\ VR v w /\ i <= k``),
 ("o_eqb_eq", ``!a b. o_eqb a b = T ==> a = b``),
 ("os_eqb_eq", ``!a b. os_eqb a b = T ==> a = b``),
 ("q_eqb_eq", ``!a b. q_eqb a b = T ==> a = b``),
 ("is_bool_eq", ``!w b. is_bool w b = T ==> w = SOME (buriJitMachine$VBool b)``),
 ("is_tailcall_ok", ``!i f n. is_tailcall i f n = T ==> tail_instr i 0 f n``),
 ("is_call_ok", ``!i d a f n. is_call i d a f n = T ==> call_instr i d a f n``),
 ("moves_prefix_ok", ``!ms r r'. moves_prefix ms r = SOME r' ==>
   r = MAP (\m. IMove (FST m) (SND m)) ms ++ r'``),
 ("chain_head_ok", ``!c d p args v e. chain_head c d p args = SOME (v,e) ==>
   p = buriKLSyntax$PCons /\ ?a. args = [a;e] /\ lit_val a = SOME v``),
 ("konst_vr_ok", ``!c v k. konst_vr c v k = T ==>
   ?w. konst c k = SOME w /\ VR v w``),
 ("chain_tail_ok", ``!c d v r r'. chain_tail c d v r = SOME r' ==>
   ?k w. r = IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r' /\
         konst c k = SOME w /\ VR v w``),
 ("suffix_tail", ``!c x r. suffix c (x :: r) ==> suffix c r``),
 ("app_same_len", ``!p q a b:instr list. p ++ a = q ++ b ==>
   LENGTH p = LENGTH q ==> a = b``),
 ("suffix_eq", ``!c a b. suffix c a ==> suffix c b ==> LENGTH a = LENGTH b ==> a = b``),
 ("find_label_suffix", ``!l iss r. find_label l iss = SOME r ==> ?p. iss = p ++ r``),
 ("lbl_ok_sound", ``!c l r. lbl_ok c l r = T ==> suffix c r ==> lbl c l = SOME r``),
 ("suffix_cons", ``!c x r. suffix c (x :: r) ==> suffix c r``),
 ("chk_sound", ``!c n.
 (!g top e dst r r'. chk c n g top e dst r = SOME r' ==>
   suffix c r ==>
   Comp c g top e dst r r' /\ suffix c r') /\
 (!g top e r l r'. chkT c n g top e r = SOME (l, r') ==>
   suffix c r ==>
   CompT c g top e l r r' /\ suffix c r') /\
 (!g top e r opr top2 r'. chkOp c n g top e r = SOME (opr, top2, r') ==>
   suffix c r ==>
   CompOp c g top e opr top2 r r' /\ suffix c r') /\
 (!g top es r os r'. chkOps c n g top es r = SOME (os, r') ==>
   suffix c r ==>
   CompOps c g top es os r r' /\ suffix c r') /\
 (!g s es r r'. chkW c n g s es r = SOME r' ==>
   suffix c r ==>
   CompW c g s es r r' /\ suffix c r') /\
 (!g s t es ms r r'. chkTA c n g s t es ms r = SOME r' ==>
   suffix c r ==>
   CompTA c g s t es ms r r' /\ suffix c r')``),
 ("chk_fn_sound", ``!c n ps b.
   IS_SOME (chk c n (bind ps 2) (2 + LENGTH ps) b DRet (code_ins c)) = T ==>
   CompFn c ps b``),
 ("check_fn_sound", ``!c ps b. check_fn c ps b = T ==> CompFn c ps b``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitLowerCheck.JitLowerCheck." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitLowerCheck.JitLowerCheck." goals;
val _ = export_theory();
