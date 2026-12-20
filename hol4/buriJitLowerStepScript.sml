open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     int_bitwiseTheory comparisonTheory stringTheory optionTheory
     buriJitFloatTheory buriJitMachineTheory buriJitEqualityTheory buriJitMemoryTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory
     buriJitDisplayTheory buriJitPrimitivesTheory buriJitProfileTheory buriJitLowerRelTheory
     sumTheory buriJitBytecodeTheory buriJitRunTheory buriJitLowerKontTheory
     buriJitLowerStableTheory buriJitLowerPrimTheory;
val _ = new_theory "buriJitLowerStep";

Definition esize_def:
 (esize (ELet _ a b) = 2 + esize a + esize b) /\
 (esize (EIf c a b) = 3 + esize c + esize a + esize b) /\
 (esize (EAnd a b) = 3 + esize a + esize b) /\
 (esize (EOr a b) = 3 + esize a + esize b) /\
 (esize (ECond cl) = 1 + esize_cond cl) /\
 (esize (EType a) = 1 + esize a) /\
 (esize (ECall _ args) = 1 + esize_args args) /\
 (esize _ = (1:num)) /\
 (esize_cond [] = 0) /\
 (esize_cond ((c,b)::cs) = 2 + esize c + esize b + esize_cond cs) /\
 (esize_args [] = 0) /\
 (esize_args (a::args) = 1 + esize a + esize_args args)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition fsize_def:
 fsize f = case f of
   KLet _ b _ => 1 + esize b
 | KIf a b _ => 1 + esize a + esize b
 | KAnd b _ => 2 + esize b
 | KOr b _ => 2 + esize b
 | KCond b rest _ => 1 + esize b + esize (ECond rest)
 | KCallArgs fnm _ es _ => esize (ECall fnm es)
 | _ => 1
End
Definition ksize_def:
 (ksize [] = 0) /\ (ksize (f::k) = fsize f + ksize k)
End
Definition msr_def:
 msr c = case c.ctl of
   Eval _ e => 1 + esize e + ksize c.kont
 | _ => 1 + ksize c.kont
End

Inductive Sstar:
 (!sealed c. Sstar sealed c c) /\
 (!sealed c c1 c2. step_r (jit_rules sealed) jit_profile c Tau c1 /\
    Sstar sealed c1 c2 ==> Sstar sealed c c2)
End
Definition TS_def:
 TS E pt m m' <=> buriJitRun$next E pt m = buriJitMachine$MTau m'
End
Inductive TStar:
 (!E pt m. TStar E pt m m) /\
 (!E pt m m1 m2. TS E pt m m1 /\ TStar E pt m1 m2 ==> TStar E pt m m2)
End
Definition TPlus_def:
 TPlus E pt m m' <=> ?m1. TS E pt m m1 /\ TStar E pt m1 m'
End

Definition FunRel_def:
 FunRel s m <=>
 (!f ps b. lookup f s.gfuns = SOME (FUser ps b) ==> ?l c caps.
   tget (lower_sym f) m.m_gfun = SOME (VClo l) /\
   tget l m.m_heap = SOME (OClo c caps) /\
   code_arity c = LENGTH ps /\ code_entry c = NONE /\ CompFn c ps b) /\
 (!f. lookup f s.gfuns = NONE ==> !l. tget (lower_sym f) m.m_gfun <> SOME (VClo l)) /\
 (!f p. lookup f s.gfuns = SOME (FPrim p) ==> prim_of_name f = SOME p) /\
 (!f p. prim_of_name f = SOME p ==> lookup f s.gfuns = SOME (FPrim p))
End
Definition Com_def:
 Com s m <=> m.m_handlers = [] /\ FunRel s m
End

Inductive MS:
 (!s g top e dst r2 rho k w m.
   Com s m /\ Comp m.m_code g top e dst m.m_rest r2 /\ MEnv m.m_fp m.m_stack g rho /\
   EnvBelow g top /\ Above m.m_fp top w /\ KC m.m_code m.m_fp m.m_stack m.m_conts w dst r2 k ==>
   MS s <|ctl := Eval rho e; kont := k; mem := s|> m) /\
 (!s g top e l r2 rho k w m.
   Com s m /\ CompT m.m_code g top e l m.m_rest r2 /\ MEnv m.m_fp m.m_stack g rho /\
   EnvBelow g top /\ Above m.m_fp top w /\ TK m.m_code m.m_fp m.m_stack m.m_conts w T l r2 k ==>
   MS s <|ctl := Eval rho e; kont := k; mem := s|> m) /\
 (!s g top e opnd top2 r2 rho k w m.
   Com s m /\ CompOp m.m_code g top e opnd top2 m.m_rest r2 /\ MEnv m.m_fp m.m_stack g rho /\
   EnvBelow g top /\ Above m.m_fp top w /\ KD m.m_code m.m_fp m.m_stack m.m_conts w opnd r2 k ==>
   MS s <|ctl := Eval rho e; kont := k; mem := s|> m) /\
 (!s v v' opnd k w m.
   Com s m /\ read_o m.m_code m.m_fp m.m_stack opnd = SOME v' /\ VR v v' /\
   KD m.m_code m.m_fp m.m_stack m.m_conts w opnd m.m_rest k ==>
   MS s <|ctl := Ret v; kont := k; mem := s|> m)
End

Inductive Out:
 (!E pt sealed s c m c' m'. Sstar sealed c c' /\
   (TPlus E pt m m' \/ (m' = m /\ msr c' < msr c)) /\ MS s c' m' ==>
   Out E pt sealed s c m) /\
 (!E pt sealed s c m v v' m1 m2.
   Sstar sealed c <|ctl := Ret v; kont := []; mem := s|> /\ TStar E pt m m1 /\
   buriJitRun$next E pt m1 = buriJitMachine$MFinal (FReturn v') m2 /\ VR v v' ==>
   Out E pt sealed s c m) /\
 (!E pt sealed s c m x l msg tv m1 m2.
   Sstar sealed c <|ctl := Throw x; kont := []; mem := s|> /\ TStar E pt m m1 /\
   buriJitRun$next E pt m1 = buriJitMachine$MFinal (FError (buriJitMachine$VExn l)) m2 /\
   tget l m2.m_heap = SOME (OExn msg tv) /\ exn_ok x msg ==>
   Out E pt sealed s c m)
End

Definition notrap_def:
 notrap k <=> EVERY (\f. case f of KTrap _ _ => F | _ => T) k
End
Definition wr_def:
 wr m r d v = set_stack (set_rest m r) (swrite (set_rest m r) d v)
End
Definition w_top_def:
 w_top (f:num) t = (\a. f + t <= a)
End
Definition OpStep_def:
 OpStep E pt sealed s m <=>
 !g top e opnd top2 r2 rho k w.
   CompOp m.m_code g top e opnd top2 m.m_rest r2 ==>
   MEnv m.m_fp m.m_stack g rho ==> EnvBelow g top ==> Above m.m_fp top w ==>
   KD m.m_code m.m_fp m.m_stack m.m_conts w opnd r2 k ==>
   Out E pt sealed s <|ctl := Eval rho e; kont := k; mem := s|> m
End

val goals = [
 ("Sstar_trans", ``!sealed a b c. Sstar sealed a b ==> Sstar sealed b c ==> Sstar sealed a c``),
 ("S1", ``!sealed c c' c2. next_r (jit_rules sealed) jit_profile c = buriKLControl$MTau c' ==>
     Sstar sealed c' c2 ==> Sstar sealed c c2``),
 ("S1'", ``!sealed c c'. next_r (jit_rules sealed) jit_profile c = buriKLControl$MTau c' ==>
     Sstar sealed c c'``),
 ("TStar_trans", ``!E pt a b c. TStar E pt a b ==> TStar E pt b c ==> TStar E pt a c``),
 ("TPlus_star", ``!E pt a b. TPlus E pt a b ==> TStar E pt a b``),
 ("FunRel_same", ``!s m m'. m'.m_gfun = m.m_gfun ==> m'.m_heap = m.m_heap ==>
    FunRel s m ==> FunRel s m'``),
 ("Out_t", ``!E pt sealed s c m m1. TS E pt m m1 ==>
    Out E pt sealed s c m1 ==> Out E pt sealed s c m``),
 ("Out_s", ``!E pt sealed s c c1 m.
    next_r (jit_rules sealed) jit_profile c = buriKLControl$MTau c1 ==>
    msr c1 < msr c ==> Out E pt sealed s c1 m ==> Out E pt sealed s c m``),
 ("K_notrap",
  ``(!c fp st cs w opnd r k. KD c fp st cs w opnd r k ==> notrap k) /\
    (!c fp st cs w gd l r k. TK c fp st cs w gd l r k ==> notrap k) /\
    (!c fp st cs w dst r k. KC c fp st cs w dst r k ==> notrap k) /\
    (!fp st cs k. RK fp st cs k ==> notrap k)``),
 ("unwind",
  ``!sealed x k s. notrap k ==>
    Sstar sealed <|ctl := Throw x; kont := k; mem := s|>
                 <|ctl := Throw x; kont := []; mem := s|>``),
 ("raise_final",
  ``!m msg v. m.m_handlers = [] ==>
    buriJitDisplay$raise m msg v = buriJitMachine$MFinal (FError (buriJitMachine$VExn m.m_next)) (SND (alloc m (OExn msg v))) /\
    tget m.m_next (SND (alloc m (OExn msg v))).m_heap = SOME (OExn msg v)``),
 ("finish_raise",
  ``!E pt sealed s c m m1 x k msg tv. m1.m_handlers = [] ==>
    buriJitRun$next E pt m = buriJitDisplay$raise m1 msg tv ==>
    Sstar sealed c <|ctl := Throw x; kont := k; mem := s|> ==>
    notrap k ==> exn_ok x msg ==> Out E pt sealed s c m``),
 ("Com_same", ``!s m m'. Com s m ==> m'.m_handlers = m.m_handlers ==>
   m'.m_gfun = m.m_gfun ==> m'.m_heap = m.m_heap ==> Com s m'``),
 ("ms_write", ``!s m r2 d v v' w k. Com s m ==>
   KC m.m_code m.m_fp m.m_stack m.m_conts w (DSlot d) r2 k ==> VR v v' ==>
   MS s (<| ctl := Ret v; kont := k; mem := s |>) (wr m r2 d v')``),
 ("lit_step", ``!sl rho e k s0 v. lit_val e = SOME v ==>
   next_r (jit_rules sl) jit_profile (<| ctl := Eval rho e; kont := k; mem := s0 |>) =
   buriKLControl$MTau (<| ctl := Ret v; kont := k; mem := s0 |>)``),
 ("esize_pos", ``!e. 1 <= esize e``),
 ("MEnv_cons", ``!f s0 g rho x d v v'. MEnv f s0 g rho ==>
   slotv s0 (f + d) = SOME v' ==> VR v v' ==>
   MEnv f s0 ((x,d)::g) ((x,v)::rho)``),
 ("EnvBelow_cons", ``!g top x d. EnvBelow g top ==> d < top ==>
   EnvBelow ((x,d)::g) top``),
 ("EnvBelow_mono", ``!g a b. EnvBelow g a ==> a <= b ==> EnvBelow g b``),
 ("Prot_below", ``!g f top. EnvBelow g top ==> Prot g f (\a. f + top <= a)``),
 ("CompOp_mono", ``!c g top e opnd top2 r r'.
   CompOp c g top e opnd top2 r r' ==> top <= top2 /\ o_below top2 opnd``),
 ("firstn_len", ``!xs:'a list. !n. LENGTH xs = n ==> TAKE n xs = xs``),
 ("skipn_len", ``!xs:'a list. !n. LENGTH xs = n ==> DROP n xs = []``),
 ("Sub_above", ``!f t. Sub (\a. f + t <= a) (\a. f <= a)``),
 ("MEnv_bind", ``!ps args f s0 i. LENGTH ps = LENGTH args ==> ArgsAt s0 (f+i) args ==>
   MEnv f s0 (bind ps i) (ZIP (ps,args))``),
 ("bind_below", ``!ps i. EnvBelow (bind ps i) (i + LENGTH ps)``),
 ("enter_shape", ``!E m' l c caps n st0 fp0 ks.
   tget l m'.m_heap = SOME (OClo c caps) ==> code_entry c = NONE ==>
   let m2 = set_ctl m' st0 fp0 c (code_ins c) ks in
   (n = code_arity c /\ E.e_stack (fp0 + code_frame c) /\
    enter E m' (VClo l) n st0 fp0 ks = raise_s m2 "stack overflow") \/
   (n = code_arity c /\ ~E.e_stack (fp0 + code_frame c) /\
    enter E m' (VClo l) n st0 fp0 ks = buriJitMachine$MTau (set_rest m2 (code_ins c))) \/
   (n <> code_arity c /\ ?msg. enter E m' (VClo l) n st0 fp0 ks = raise m2 msg VCleared)``),
 ("enter_out", ``!E pt sealed s c0 k0 m0 m' f args k1 ps b l c caps n st0 fp0 ks.
   Com s m' ==> next_r (jit_rules sealed) jit_profile c0 =
     call_named_r (jit_rules sealed) jit_profile f args k1 s ==>
   running_state c0 ==> c0.kont = k0 ==> c0.mem = s ==> notrap k0 ==> notrap k1 ==>
   lookup f s.gfuns = SOME (FUser ps b) ==> tget l m'.m_heap = SOME (OClo c caps) ==>
   code_arity c = LENGTH ps ==> code_entry c = NONE ==> CompFn c ps b ==>
   n = LENGTH args ==> buriJitRun$next E pt m0 = enter E m' (VClo l) n st0 fp0 ks ==>
   RK fp0 st0 ks k1 ==> ArgsAt st0 (fp0 + 2) args ==> Out E pt sealed s c0 m0``),
 ("undefined_out", ``!E pt sealed s c0 k0 m0 m' f args k1 g0.
   Com s m' ==> next_r (jit_rules sealed) jit_profile c0 = call_named_r (jit_rules sealed) jit_profile f args k1 s ==>
   lookup f s.gfuns = NONE ==> notrap k1 ==> c0.kont = k0 ==>
   buriJitRun$next E pt m0 = g0 (callee_named m' (lower_sym f)) ==>
   (!mv. g0 (INR mv) = mv) ==> Out E pt sealed s c0 m0``),
 ("ArgsAt_snoc", ``!s0 vs a v v'. ArgsAt s0 a vs ==> slotv s0 (a + LENGTH vs) = SOME v' ==>
   VR v v' ==> ArgsAt s0 a (vs ++ [v])``),
 ("named_call", ``!E pt sealed s c0 k0 m f args k1 i d a n r1 w1.
   Com s m ==> next_r (jit_rules sealed) jit_profile c0 = call_named_r (jit_rules sealed) jit_profile f args k1 s ==>
   running_state c0 = T ==> c0.kont = k0 ==> c0.mem = s ==> notrap k0 ==> not_prim_name f ==>
   m.m_rest = i::r1 ==> call_instr i d a (lower_sym f) n ==> n = LENGTH args ==>
   ArgsAt m.m_stack (m.m_fp + a + 2) args ==> Above m.m_fp a w1 ==> w1 (m.m_fp + d) ==>
   KD m.m_code m.m_fp m.m_stack m.m_conts w1 (OSlot d) r1 k1 ==> Out E pt sealed s c0 m``),
 ("loc_notin", ``!ms i. ~MEM i (MAP FST ms) ==> loc ms i = i``),
 ("loc_in", ``!ms u v. ALL_DISTINCT (MAP FST ms) ==> MEM (u,v) ms ==> loc ms u = v``),
 ("ParamAt_read", ``!f s0 ms i vs j. ParamAt f s0 ms i vs ==> i <= j ==> j < i + LENGTH vs ==>
   ?v'. slotv s0 (f + loc ms j) = SOME v'``),
 ("run_moves", ``!E pt ms r m lim.
   m.m_rest = MAP (\x. IMove (FST x) (SND x)) ms ++ r ==>
   EVERY (\x. FST x < lim /\ lim <= SND x) ms ==> ALL_DISTINCT (MAP FST ms) ==>
   (!x. MEM x ms ==> ?v. slotv m.m_stack (m.m_fp + SND x) = SOME v) ==>
   ?m2. TStar E pt m m2 /\ m2.m_rest = r /\ m2.m_fp = m.m_fp /\ m2.m_code = m.m_code /\
     m2.m_conts = m.m_conts /\ m2.m_handlers = m.m_handlers /\ m2.m_gfun = m.m_gfun /\
     m2.m_heap = m.m_heap /\
     (!j. j < lim ==> slotv m2.m_stack (m.m_fp + j) = slotv m.m_stack (m.m_fp + loc ms j)) /\
     (!a. a < m.m_fp ==> slotv m2.m_stack a = slotv m.m_stack a)``),
 ("PA_to_AA", ``!f s0 s2 ms i vs. ParamAt f s0 ms i vs ==>
   (!j. i <= j ==> j < i + LENGTH vs ==> slotv s2 (f + j) = slotv s0 (f + loc ms j)) ==>
   ArgsAt s2 (f + i) vs``),
 ("ParamAt_snoc", ``!f s0 ms vs i v v'. ParamAt f s0 ms i vs ==>
   slotv s0 (f + loc ms (i + LENGTH vs)) = SOME v' ==> VR v v' ==>
   ParamAt f s0 ms i (vs ++ [v])``),
 ("ParamAt_ms", ``!f s0 ms ms2 i vs. ParamAt f s0 ms i vs ==>
   (!j. i <= j ==> j < i + LENGTH vs ==> loc ms2 j = loc ms j) ==>
   ParamAt f s0 ms2 i vs``),
 ("tail_fire", ``!E pt sealed s c0 k0 m f args k1 ms i n r1 lim.
   Com s m ==> next_r (jit_rules sealed) jit_profile c0 =
     call_named_r (jit_rules sealed) jit_profile f args k1 s ==>
   running_state c0 = T ==> c0.kont = k0 ==> c0.mem = s ==> notrap k0 ==> not_prim_name f ==>
   m.m_rest = MAP (\x. IMove (FST x) (SND x)) ms ++ (i::r1) ==>
   tail_instr i 0 (lower_sym f) n ==> n = LENGTH args ==> lim = n + 2 ==>
   EVERY (\x. (2 <= FST x /\ FST x < lim) /\ lim <= SND x) ms ==>
   ALL_DISTINCT (MAP FST ms) ==> ParamAt m.m_fp m.m_stack ms 2 args ==>
   RK m.m_fp m.m_stack m.m_conts k1 ==> Out E pt sealed s c0 m``),
 ("kill_lookup", ``!g s0 x. lookup x (kill s0 g) =
   if slot_is (lookup x g) s0 then NONE else lookup x g``),
 ("kill_sub", ``!g s0 x u. lookup x (kill s0 g) = SOME u ==> lookup x g = SOME u /\ u <> s0``),
 ("MEnv_kill", ``!f s1 g rho s0. MEnv f s1 g rho ==> MEnv f s1 (kill s0 g) rho``),
 ("EnvBelow_kill", ``!g t s0. EnvBelow g t ==> EnvBelow (kill s0 g) t``),
 ("ta_start", ``!s m rho a es ms r0 r1 i s0 t f vals k1 g n.
   Com s m ==> m.m_rest = r0 ==> CompTA m.m_code g s0 t (a::es) ms r0 (i::r1) ==>
   MEnv m.m_fp m.m_stack g rho ==> EnvBelow g t ==> not_prim_name f ==>
   s0 = 2 + LENGTH vals ==> n = LENGTH vals + 1 + LENGTH es ==> n + 2 <= t ==>
   tail_instr i 0 (lower_sym f) n ==>
   EVERY (\x. (2 <= FST x /\ FST x < s0) /\ (n + 2 <= SND x /\ SND x < t)) ms ==>
   ALL_DISTINCT (MAP FST ms) ==> ParamAt m.m_fp m.m_stack ms 2 (REVERSE vals) ==>
   RK m.m_fp m.m_stack m.m_conts k1 ==>
   MS s <|ctl := Eval rho a; kont := KCallArgs f vals es rho :: k1; mem := s|> m``),
 ("read_eq", ``!m opnd. read_op m opnd = read_o m.m_code m.m_fp m.m_stack opnd``),
 ("n_const", ``!E pt m d k r v. m.m_rest = IConst d k :: r ==>
   konst m.m_code k = SOME v ==> TS E pt m (wr m r d v)``),
 ("n_move", ``!E pt m d s0 r v. m.m_rest = IMove d s0 :: r ==>
   slotv m.m_stack (m.m_fp + s0) = SOME v ==> TS E pt m (wr m r d v)``),
 ("n_jump", ``!E pt m e r r1. m.m_rest = IJump e :: r ==>
   lbl m.m_code e = SOME r1 ==> TS E pt m (set_rest m r1)``),
 ("n_label", ``!E pt m l r. m.m_rest = ILabel l::r ==> TS E pt m (set_rest m r)``),
 ("n_prim", ``!E pt m d q ops r args. m.m_rest = IPrim d q ops::r ==>
   all_some (MAP (read_op (set_rest m r)) ops) = SOME args ==>
   buriJitRun$next E pt m =
     (if allocates q /\ E.e_oom m.m_allocs then raise_s (set_rest m r) "out of memory"
      else prim_step E pt (set_rest m r) d q args)``),
 ("n_ret", ``!E pt m opr r v. m.m_rest = IReturn opr::r ==>
   read_o m.m_code m.m_fp m.m_stack opr = SOME v ==>
   buriJitRun$next E pt m = do_return (set_rest m r) v``),
 ("n_jif", ``!E pt m opr l r v. m.m_rest = IJumpIfFalse opr l::r ==>
   read_o m.m_code m.m_fp m.m_stack opr = SOME v ==>
   buriJitRun$next E pt m =
    (case v of
       VBool T => buriJitMachine$MTau (set_rest m r)
     | VBool F => (case find_label l (code_ins m.m_code) of
         SOME r' => buriJitMachine$MTau (set_rest (set_rest m r) r')
       | NONE => buriJitMachine$MStuck RBadLabel)
     | _ => raise_v (set_rest m r) "~S is not a boolean" v)``),
 ("Com_rest", ``!s m r. Com s m ==> Com s (set_rest m r)``),
 ("notrap_kc", ``!c f s0 ks w d r k. KC c f s0 ks w d r k ==> notrap k``),
 ("notrap_kd", ``!c f s0 ks w opnd r k. KD c f s0 ks w opnd r k ==> notrap k``),
 ("notrap_tk", ``!c f s0 ks w gd l r k. TK c f s0 ks w gd l r k ==> notrap k``),
 ("tk_label", ``!c f s0 ks w gd l r k. TK c f s0 ks w gd l r k ==>
    ?re. lbl c l = SOME re``),
 ("tk_true", ``!E pt sealed c f s0 ks w gd l r k. TK c f s0 ks w gd l r k ==>
    !s m. Com s m ==> m.m_code = c ==> m.m_fp = f ==> m.m_stack = s0 ==> m.m_conts = ks ==>
    m.m_rest = r ==>
    Out E pt sealed s <|ctl := Ret (buriKLValue$VBool T); kont := k; mem := s|> m``),
 ("tk_false", ``!E pt sealed c f s0 ks w gd l r k. TK c f s0 ks w gd l r k ==>
    !s m re. Com s m ==> m.m_code = c ==> m.m_fp = f ==> m.m_stack = s0 ==> m.m_conts = ks ==>
    lbl c l = SOME re ==> m.m_rest = re ==>
    Out E pt sealed s <|ctl := Ret (buriKLValue$VBool F); kont := k; mem := s|> m``),
 ("tk_nb", ``!sealed c f s0 ks w gd l r k. TK c f s0 ks w gd l r k ==> gd = T ==>
    !s v. (!b. v <> buriKLValue$VBool b) ==>
    ?k'. Sstar sealed <|ctl := Ret v; kont := k; mem := s|>
      <|ctl := Throw XNotBoolean; kont := k'; mem := s|> /\ notrap k'``),
 ("all_some_app", ``!(g:'a -> 'b option) a b xa xb.
   buriJitLoader$all_some (MAP g a) = SOME xa ==>
   buriJitLoader$all_some (MAP g b) = SOME xb ==>
   buriJitLoader$all_some (MAP g (a ++ b)) = SOME (xa ++ xb)``),
 ("done_all", ``!c f s0 vals dops. DoneR c f s0 vals dops ==>
   !m. m.m_code = c ==> m.m_fp = f ==> m.m_stack = s0 ==>
   ?xs. buriJitLoader$all_some (MAP (read_op m) (REVERSE dops)) = SOME xs /\
        LIST_REL VR (REVERSE vals) xs``),
 ("prim_call", ``!sealed s f p args k out. lookup f s.gfuns = SOME (FPrim p) ==>
   LENGTH args = prim_arity p ==>
   prim_rule_r (jit_rules sealed) jit_profile p args s = PDone out ==>
   call_named_r (jit_rules sealed) jit_profile f args k s =
     buriKLControl$MTau (pout_config jit_profile out [] k s)``),
 ("below_safe", ``!f top l. EVERY (o_below top) l ==> EVERY (o_safe f (w_top f top)) l``),
 ("below_mono", ``!a b l. a <= b ==> EVERY (o_below a) l ==> EVERY (o_below b) l``),
 ("o_below_mono", ``!a b opnd. a <= b ==> o_below a opnd ==> o_below b opnd``),
 ("Ops_nil", ``!c g top ops r r'. CompOps c g top [] ops r r' ==> ops = [] /\ r = r'``),
 ("Ops_cons", ``!c g top e es ops r r'. CompOps c g top (e::es) ops r r' ==>
   ?opnd os top2 r1. ops = opnd::os /\ CompOp c g top e opnd top2 r r1 /\
     CompOps c g top2 es os r1 r'``),
 ("W_nil_inv", ``!c g s0 r r'. CompW c g s0 [] r r' ==> r = r'``),
 ("W_cons_inv", ``!c g s0 e es r r'. CompW c g s0 (e::es) r r' ==>
     ?r1. Comp c g (s0 + 1) e (DSlot s0) r r1 /\ CompW c g (s0 + 1) es r1 r'``),
 ("TA_nil_inv", ``!c g s0 tt ms r r'. CompTA c g s0 tt [] ms r r' ==>
     r = MAP (\x. IMove (FST x) (SND x)) ms ++ r'``),
 ("guard_read", ``!m q os ys. all_some (MAP (read_op m) os) = SOME ys ==>
     pguard m.m_code q os = T ==> vguard q ys = T``),
 ("ret_prim", ``!E pt sealed s v v' m opnd f p q vals es rho k1 g top ops dops d r1 w w1.
   Com s m ==> read_o m.m_code m.m_fp m.m_stack opnd = SOME v' ==> VR v v' ==>
   prim_of_name f = SOME p ==> pmap p = SOME q ==>
   LENGTH vals + 1 + LENGTH es = prim_arity p ==>
   MEnv m.m_fp m.m_stack g rho ==> Prot g m.m_fp w ==> EnvBelow g top ==>
   CompOps m.m_code g top es ops m.m_rest (IPrim d q (REVERSE dops ++ (opnd :: ops)) :: r1) ==>
   pguard m.m_code q (REVERSE dops ++ (opnd :: ops)) = T ==>
   DoneR m.m_code m.m_fp m.m_stack vals dops ==> EVERY (o_safe m.m_fp w) dops ==>
   EVERY (o_below top) dops ==> o_below top opnd ==>
   Sub w w1 ==> Above m.m_fp top w1 ==> w1 (m.m_fp + d) ==>
   KD m.m_code m.m_fp m.m_stack m.m_conts w1 (OSlot d) r1 k1 ==>
   Out E pt sealed s <|ctl := Ret v; kont := KCallArgs f vals es rho :: k1; mem := s|> m``),
 ("ret_call", ``!E pt sealed s v v' m f vals es rho k1 g a s0 d n i r1 w1.
   Com s m ==> slotv m.m_stack (m.m_fp + s0) = SOME v' ==> VR v v' ==>
   not_prim_name f ==> s0 = a + 2 + LENGTH vals ==>
   n = LENGTH vals + 1 + LENGTH es ==>
   MEnv m.m_fp m.m_stack g rho ==> EnvBelow g (s0 + 1) ==>
   CompW m.m_code g (s0 + 1) es m.m_rest (i :: r1) ==> call_instr i d a (lower_sym f) n ==>
   ArgsAt m.m_stack (m.m_fp + a + 2) (REVERSE vals) ==>
   Above m.m_fp a w1 ==> w1 (m.m_fp + d) ==>
   KD m.m_code m.m_fp m.m_stack m.m_conts w1 (OSlot d) r1 k1 ==>
   Out E pt sealed s <|ctl := Ret v; kont := KCallArgs f vals es rho :: k1; mem := s|> m``),
 ("ret_tail", ``!E pt sealed s v v' m f vals es rho k1 g s0 t ms n i r1.
   Com s m ==> slotv m.m_stack (m.m_fp + loc ms s0) = SOME v' ==> VR v v' ==>
   not_prim_name f ==> s0 = 2 + LENGTH vals ==>
   n = LENGTH vals + 1 + LENGTH es ==> n + 2 <= t ==>
   MEnv m.m_fp m.m_stack g rho ==> EnvBelow g t ==>
   CompTA m.m_code g (s0 + 1) t es ms m.m_rest (i :: r1) ==> tail_instr i 0 (lower_sym f) n ==>
   EVERY (\x. (2 <= FST x /\ FST x < s0 + 1) /\ (n + 2 <= SND x /\ SND x < t)) ms ==>
   ALL_DISTINCT (MAP FST ms) ==> ParamAt m.m_fp m.m_stack ms 2 (REVERSE vals) ==>
   RK m.m_fp m.m_stack m.m_conts k1 ==>
   Out E pt sealed s <|ctl := Ret v; kont := KCallArgs f vals es rho :: k1; mem := s|> m``),
 ("RK_inv", ``!f s0 ks k. RK f s0 ks k ==> (ks = [] /\ k = []) \/
   (?c r d a cs w. ks = Cont c r d a :: cs /\ a <= f /\ Above (f - a) a w /\
   KD c (f - a) s0 cs w (OSlot d) r k /\ w (f - a + d))``),
 ("step_ret", ``!E pt sealed c f s0 ks w opnd r k.
   KD c f s0 ks w opnd r k ==>
   !s v v' m. Com s m ==> m.m_code = c ==> m.m_fp = f ==>
   m.m_stack = s0 ==> m.m_conts = ks ==> m.m_rest = r ==>
   read_o c f s0 opnd = SOME v' ==> VR v v' ==>
   Out E pt sealed s <|ctl := Ret v; kont := k; mem := s|> m``),
 ("KD_of_KC", ``!c f s0 ks w d r k.
   KC c f s0 ks w (DSlot d) r k ==>
   w (f + d) /\ KD c f s0 ks w (OSlot d) r k``),
 ("RK_of_KC", ``!c f s0 ks w r k.
   KC c f s0 ks w DRet r k ==> Sub w (\a. f <= a) /\ RK f s0 ks k``),
 ("step_eval0", ``!E pt sealed s m e g top dst r2 rho k w.
   (dst = DRet ==> OpStep E pt sealed s m) ==> Com s m ==>
   Comp m.m_code g top e dst m.m_rest r2 ==>
   MEnv m.m_fp m.m_stack g rho ==> EnvBelow g top ==> Above m.m_fp top w ==>
   KC m.m_code m.m_fp m.m_stack m.m_conts w dst r2 k ==>
   Out E pt sealed s <|ctl := Eval rho e; kont := k; mem := s|> m``),
 ("step_op", ``!E pt sealed s m. Com s m ==> OpStep E pt sealed s m``),
 ("step_eval", ``!E pt sealed s m e g top dst r2 rho k w.
   Com s m ==> Comp m.m_code g top e dst m.m_rest r2 ==>
   MEnv m.m_fp m.m_stack g rho ==> EnvBelow g top ==> Above m.m_fp top w ==>
   KC m.m_code m.m_fp m.m_stack m.m_conts w dst r2 k ==>
   Out E pt sealed s <|ctl := Eval rho e; kont := k; mem := s|> m``),
 ("step_test", ``!E pt sealed s m e g top l r2 rho k w.
   Com s m ==> CompT m.m_code g top e l m.m_rest r2 ==>
   MEnv m.m_fp m.m_stack g rho ==> EnvBelow g top ==> Above m.m_fp top w ==>
   TK m.m_code m.m_fp m.m_stack m.m_conts w T l r2 k ==>
   Out E pt sealed s <|ctl := Eval rho e; kont := k; mem := s|> m``),
 ("sim", ``!E pt sealed s c m. MS s c m ==> Out E pt sealed s c m``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso length (type_vars_in_term tm) = (if id = "all_some_app" then 2 else if id = "firstn_len" orelse id = "skipn_len" then 1 else 0)
 then print ("BURI_GOAL JitLowerStep.JitLowerStep." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitLowerStep.JitLowerStep." goals;
val _ = export_theory();
