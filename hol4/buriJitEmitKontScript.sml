open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     buriJitBytecodeTheory buriJitMachineTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriJitLowerRelTheory
     buriKLParseTheory buriJitLowerKontTheory buriJitLowerCheckTheory buriJitEmitRelTheory;
val _ = new_theory "buriJitEmitKont";

Definition pmapx_def:
 pmapx p = case p of
 buriKLSyntax$PIntern => SOME buriJitMachine$PIntern
 |  buriKLSyntax$PPos => SOME buriJitMachine$PPos
 |  buriKLSyntax$PTlstr => SOME buriJitMachine$PTlstr
 |  buriKLSyntax$PCn => SOME buriJitMachine$PCn
 |  buriKLSyntax$PStr => SOME buriJitMachine$PStr
 |  buriKLSyntax$PStringP => SOME buriJitMachine$PStringp
 |  buriKLSyntax$PNToString => SOME buriJitMachine$PNString
 |  buriKLSyntax$PStringToN => SOME buriJitMachine$PStringN
 |  buriKLSyntax$PSet => SOME buriJitMachine$PSet
 |  buriKLSyntax$PValue => SOME buriJitMachine$PValue
 |  buriKLSyntax$PSimpleError => SOME buriJitMachine$PSimpleError
 |  buriKLSyntax$PErrorToString => SOME buriJitMachine$PErrorToString
 |  buriKLSyntax$PCons => SOME buriJitMachine$PCons
 |  buriKLSyntax$PHd => SOME buriJitMachine$PHd
 |  buriKLSyntax$PTl => SOME buriJitMachine$PTl
 |  buriKLSyntax$PConsP => SOME buriJitMachine$PConsp
 |  buriKLSyntax$PEqual => SOME buriJitMachine$PEq
 |  buriKLSyntax$PEvalKL => NONE
 |  buriKLSyntax$PAbsvector => SOME buriJitMachine$PAbsvector
 |  buriKLSyntax$PAddressSet => SOME buriJitMachine$PSetAddress
 |  buriKLSyntax$PAddressGet => SOME buriJitMachine$PGetAddress
 |  buriKLSyntax$PAbsvectorP => SOME buriJitMachine$PAbsvectorp
 |  buriKLSyntax$PWriteByte => SOME buriJitMachine$PWriteByte
 |  buriKLSyntax$PReadByte => SOME buriJitMachine$PReadByte
 |  buriKLSyntax$POpen => SOME buriJitMachine$POpen
 |  buriKLSyntax$PClose => SOME buriJitMachine$PClose
 |  buriKLSyntax$PGetTime => SOME buriJitMachine$PGetTime
 |  buriKLSyntax$PAdd => SOME buriJitMachine$PAdd
 |  buriKLSyntax$PSub => SOME buriJitMachine$PSub
 |  buriKLSyntax$PMul => SOME buriJitMachine$PMul
 |  buriKLSyntax$PDiv => SOME buriJitMachine$PDiv
 |  buriKLSyntax$PGt => SOME buriJitMachine$PGt
 |  buriKLSyntax$PLt => SOME buriJitMachine$PLt
 |  buriKLSyntax$PGe => SOME buriJitMachine$PGe
 |  buriKLSyntax$PLe => SOME buriJitMachine$PLe
 |  buriKLSyntax$PNumberP => SOME buriJitMachine$PNumberp
End

Definition frame_prim_def:
 frame_prim c q ops = case q of
   buriJitMachine$PAbsvector => F
 | buriJitMachine$PErrorToString => F
 | buriJitMachine$POpen => F
 | buriJitMachine$PClose => F
 | buriJitMachine$PReadByte => F
 | buriJitMachine$PWriteByte => F
 | _ => pguard c q ops
End
Definition do_name_def:
 do_name = buriKLParse$kw "do"
End
Definition chain_def:
 (chain h [] = h) /\
 (chain h (as1::ass) = chain (EApp h as1) ass)
End
Definition quiet_of_def:
 quiet_of rh = case rh of IException _ :: _ => F | _ => T
End

Definition MEnv'_def:
 MEnv' (V:value -> jitval -> bool) fp st cv caps (g:env) rho <=>
 (!x s. lookup x g = SOME s ==> ?v v'.
   lookup x rho = SOME v /\ slotv st (fp+s) = SOME v' /\ V v v') /\
 (!i x. oEL i cv = SOME x ==> lookup x g = NONE ==> ?v v'.
   lookup x rho = SOME v /\ oEL i caps = SOME v' /\ V v v')
End
Definition CCtx_def:
 CCtx (HeapClo:positive -> code -> jitval list -> bool) c (cv:num list list) caps fp st <=>
 cv = [] \/ ?p. slotv st (fp+1) = SOME (buriJitMachine$VClo p) /\ HeapClo p c caps
End

Inductive DoneR':
 (!(V:value -> jitval -> bool) c fp st. DoneR' V c fp st [] []) /\
 (!(V:value -> jitval -> bool) c fp st v v' opnd vs os.
   read_o c fp st opnd = SOME v' /\ V v v' /\ DoneR' V c fp st vs os ==>
   DoneR' V c fp st (v::vs) (opnd::os))
End
Inductive ArgsAt':
 (!(V:value -> jitval -> bool) st a. ArgsAt' V st a []) /\
 (!(V:value -> jitval -> bool) st a v v' vs. slotv st a = SOME v' /\ V v v' /\ ArgsAt' V st (a+1) vs ==>
   ArgsAt' V st a (v::vs))
End
Inductive ParamAt':
 (!(V:value -> jitval -> bool) fp st ms i. ParamAt' V fp st ms i []) /\
 (!(V:value -> jitval -> bool) fp st ms i v v' vs.
   slotv st (fp + loc ms i) = SOME v' /\ V v v' /\ ParamAt' V fp st ms (i+1) vs ==>
   ParamAt' V fp st ms i (v::vs))
End

Inductive KD':
 (* KD'_ret *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd r k.
     Sub w (\a. fp <= a) /\ RK' V HeapClo DoK fp st cs hs k ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd (IReturn opnd :: r) k) /\
 (* KD'_jump *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd e r r1 k.
     lbl c e = SOME r1 /\ KD' V HeapClo DoK c cv caps fp st cs hs w opnd r1 k ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd (IJump e :: r) k) /\
 (* KD'_label *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd l r k.
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd r k ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd (ILabel l :: r) k) /\
 (* KD'_let *)
 (!V HeapClo DoK c cv caps fp st cs hs w d r x b rho k1 g top dst r2 w1.
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\ d < top /\
     EmitComp c cv ((x, d) :: g) top b dst r r2 /\ Sub w w1 /\ Above fp top w1 /\
     KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r2 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot d) r (KLet x b rho :: k1)) /\
 (* KD'_lett *)
 (!V HeapClo DoK c cv caps fp st cs hs w d r x b rho k1 g top l r2 w1.
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\ d < top /\
     EmitCompT c cv ((x, d) :: g) top b l r r2 /\ Sub w w1 /\ Above fp top w1 /\
     TK' V HeapClo DoK c cv caps fp st cs hs w1 T l r2 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot d) r (KLet x b rho :: k1)) /\
 (* KD'_test *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd l r k.
     TK' V HeapClo DoK c cv caps fp st cs hs w T l r k ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd (IJumpIfFalse opnd l :: r) k) /\
 (* KD'_prim *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd r f p q vals es rho k1 g top ops dops d r1 w1.
     prim_of_name f = SOME p /\ pmapx p = SOME q /\
     (LENGTH vals + 1 + LENGTH es) = prim_arity p /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\
     EmitCompOps c cv g top es ops r (IPrim d q (REVERSE dops ++ (opnd :: ops)) :: r1) /\
     frame_prim c q (REVERSE dops ++ (opnd :: ops)) = T /\
     DoneR' V c fp st vals dops /\ EVERY (o_safe fp w) dops /\
     EVERY (o_below top) dops /\ o_below top opnd /\
     Sub w w1 /\ Above fp top w1 /\ w1 (fp + d) /\ KD' V HeapClo DoK c cv caps fp st cs hs w1 (OSlot d) r1 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd r (KCallArgs f vals es rho :: k1)) /\
 (* KD'_call *)
 (!V HeapClo DoK c cv caps fp st cs hs w r f vals es rho k1 g a s d n i r1 w1.
     not_prim_name f /\ s = a + 2 + (LENGTH vals) /\
     n = (LENGTH vals + 1 + LENGTH es) /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g (s + 1) /\
     EmitCompW c cv g (s + 1) es r (i :: r1) /\ call_instr i d a (lower_sym f) n /\
     ArgsAt' V st (fp + a + 2) (REVERSE vals) /\ Sub w (\x. fp + s <= x) /\
     Sub w w1 /\ Above fp a w1 /\ w1 (fp + d) /\ KD' V HeapClo DoK c cv caps fp st cs hs w1 (OSlot d) r1 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot s) r (KCallArgs f vals es rho :: k1)) /\
 (* KD'_tail *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd r f vals es rho k1 g s t t0 ms n i r1.
     not_prim_name f /\ s = 2 + (LENGTH vals) /\
     n = (LENGTH vals + 1 + LENGTH es) /\ n + 2 <= t0 /\ t0 <= t /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g t /\
     EmitCompTA c cv g (s + 1) t es ms r (i :: r1) /\ tail_instr i 0 (lower_sym f) n /\
     opnd = OSlot (loc ms s) /\ loc ms s < t /\
     EVERY (\m. 2 <= FST m /\ FST m < s + 1 /\ n + 2 <= SND m /\ SND m < t) ms /\ ALL_DISTINCT (MAP FST ms) /\
     (!j. 2 <= j /\ j < s ==> loc ms j = j \/ n + 2 <= loc ms j /\ loc ms j < t0) /\
     ParamAt' V fp st ms 2 (REVERSE vals) /\
     Sub w (\x. x = fp + s \/ fp + t0 <= x) /\ RK' V HeapClo DoK fp st cs hs k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd r (KCallArgs f vals es rho :: k1)) /\
 (* KD'_trap *)
 (!V HeapClo DoK c cv caps fp st cs hs w s r1 x hb rho k1 g top lH rh dst r2 w1.
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\ lbl c lH = SOME rh /\
     ((?rh'. rh = IException top :: rh' /\ EmitComp c cv ((x, top) :: g) (top + 1) hb dst rh' r2) \/
      (quiet_of rh = T /\ EmitComp c cv g (top + 1) hb dst rh r2)) /\
     Sub w w1 /\ Above fp top w1 /\ KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r2 k1 /\
     KD' V HeapClo DoK c cv caps fp st cs hs w1 (OSlot s) r1 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs (Handler c lH fp cs (quiet_of rh) :: hs) w (OSlot s) (IPopHandler :: r1)
       (KTrap (ELam x hb) rho :: k1)) /\
 (* KD'_head_call *)
 (!V HeapClo DoK c cv caps fp st cs hs w r args rho k1 g a s d n r1 w1.
     s = a + 1 /\ n = (LENGTH args) /\ (LENGTH args <= 1) /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g (s + 1) /\
     EmitCompW c cv g (s + 1) args r (ICallValue d a n :: r1) /\ Sub w (\x. fp + s <= x) /\
     Sub w w1 /\ Above fp a w1 /\ w1 (fp + d) /\ KD' V HeapClo DoK c cv caps fp st cs hs w1 (OSlot d) r1 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot s) r (KHead args rho :: k1)) /\
 (* KD'_head_tail *)
 (!V HeapClo DoK c cv caps fp st cs hs w r args rho k1 g a s n r1.
     s = a + 1 /\ n = (LENGTH args) /\ (LENGTH args <= 1) /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g (s + 1) /\
     EmitCompW c cv g (s + 1) args r (ITailValue a n :: r1) /\ Sub w (\x. fp + s <= x) /\
     Sub w (\x. fp <= x) /\ RK' V HeapClo DoK fp st cs hs k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot s) r (KHead args rho :: k1)) /\
 (* KD'_args_call *)
 (!V HeapClo DoK c cv caps fp st cs hs w r fv fv' done rest rho k1 g a s d n r1 w1.
     s = a + 2 + (LENGTH done) /\ n = (LENGTH done + 1 + LENGTH rest) /\
     done = [] /\ rest = [] /\ slotv st (fp + a + 1) = SOME fv' /\ V fv fv' /\ ArgsAt' V st (fp + a + 2) (REVERSE done) /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g (s + 1) /\
     EmitCompW c cv g (s + 1) rest r (ICallValue d a n :: r1) /\ Sub w (\x. fp + s <= x) /\
     Sub w w1 /\ Above fp a w1 /\ w1 (fp + d) /\ KD' V HeapClo DoK c cv caps fp st cs hs w1 (OSlot d) r1 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot s) r (KArgs fv done rest rho :: k1)) /\
 (* KD'_args_tail *)
 (!V HeapClo DoK c cv caps fp st cs hs w r fv fv' done rest rho k1 g a s n r1.
     s = a + 2 + (LENGTH done) /\ n = (LENGTH done + 1 + LENGTH rest) /\
     done = [] /\ rest = [] /\ slotv st (fp + a + 1) = SOME fv' /\ V fv fv' /\ ArgsAt' V st (fp + a + 2) (REVERSE done) /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g (s + 1) /\
     EmitCompW c cv g (s + 1) rest r (ITailValue a n :: r1) /\ Sub w (\x. fp + s <= x) /\
     Sub w (\x. fp <= x) /\ RK' V HeapClo DoK fp st cs hs k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot s) r (KArgs fv done rest rho :: k1)) /\
 (* KD'_hbind *)
 (!V HeapClo DoK c cv caps fp st cs hs w s r x ass rho k1 g top dst r2 w1.
     ~MEM x (FLAT (MAP buriJitLowerCheck$vars (FLAT ass))) /\ ass <> [] /\
     EVERY (\as1. (LENGTH as1 <= 1)) ass /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\ s < top /\
     EmitComp c cv ((x, s) :: g) top (chain (EVar x) ass) dst r r2 /\
     Sub w w1 /\ Above fp top w1 /\ KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r2 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot s) r (MAP (\as1. KHead as1 rho) ass ++ k1)) /\
 (* KD'_do1 *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd r y rho k1 g top dst r2 w1.
     DoK /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\
     EmitComp c cv g top y dst r r2 /\ Sub w w1 /\ Above fp top w1 /\ KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r2 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd r (KCallArgs do_name [] [y] rho :: k1)) /\
 (* KD'_do1t *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd r y rho k1 g top l r2 w1.
     DoK /\
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\
     EmitCompT c cv g top y l r r2 /\ Sub w w1 /\ Above fp top w1 /\ TK' V HeapClo DoK c cv caps fp st cs hs w1 T l r2 k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd r (KCallArgs do_name [] [y] rho :: k1)) /\
 (* KD'_do2 *)
 (!V HeapClo DoK c cv caps fp st cs hs w opnd r v rho k1.
     DoK /\ KD' V HeapClo DoK c cv caps fp st cs hs w opnd r k1 ==>
     KD' V HeapClo DoK c cv caps fp st cs hs w opnd r (KCallArgs do_name [v] [] rho :: k1)) /\
 (* TK'_if *)
 (!V HeapClo DoK c cv caps fp st cs hs w l r a b rho k1 g top dst r2 r3 r4 w1.
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\
     EmitComp c cv g top a dst r r2 /\ lbl c l = SOME r3 /\ EmitComp c cv g top b dst r3 r4 /\
     Sub w w1 /\ Above fp top w1 /\ KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r2 k1 /\ KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r4 k1 ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w T l r (KIf a b rho :: k1)) /\
 (* TK'_cond *)
 (!V HeapClo DoK c cv caps fp st cs hs w l r a rest rho k1 g top dst r2 r3 r4 w1.
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\
     EmitComp c cv g top a dst r r2 /\ lbl c l = SOME r3 /\ EmitComp c cv g top (ECond rest) dst r3 r4 /\
     Sub w w1 /\ Above fp top w1 /\ KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r2 k1 /\ KC' V HeapClo DoK c cv caps fp st cs hs w1 dst r4 k1 ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w T l r (KCond a rest rho :: k1)) /\
 (* TK'_and *)
 (!V HeapClo DoK c cv caps fp st cs hs w gd l r y rho k1 g top r2 w1.
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\
     EmitCompT c cv g top y l r r2 /\ Sub w w1 /\ Above fp top w1 /\
     TK' V HeapClo DoK c cv caps fp st cs hs w1 gd l r2 k1 ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w T l r (KAnd y rho :: k1)) /\
 (* TK'_andr *)
 (!V HeapClo DoK c cv caps fp st cs hs w gd l r k1 w1.
     Sub w w1 /\ TK' V HeapClo DoK c cv caps fp st cs hs w1 gd l r k1 ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w T l r (KAndR :: k1)) /\
 (* TK'_or *)
 (!V HeapClo DoK c cv caps fp st cs hs w gd l nx r1 y rho k1 g top r2 r3 w1.
     MEnv' V fp st cv caps g rho /\ Prot g fp w /\ EnvBelow g top /\
     lbl c nx = SOME r2 /\ EmitCompT c cv g top y l r2 r3 /\ Sub w w1 /\ Above fp top w1 /\
     TK' V HeapClo DoK c cv caps fp st cs hs w1 gd l r3 k1 /\ TK' V HeapClo DoK c cv caps fp st cs hs w1 gd l r1 k1 ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w T nx r1 (KOr y rho :: k1)) /\
 (* TK'_orr *)
 (!V HeapClo DoK c cv caps fp st cs hs w gd l r k1 w1.
     Sub w w1 /\ TK' V HeapClo DoK c cv caps fp st cs hs w1 gd l r k1 ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w T l r (KOrR :: k1)) /\
 (* TK'_jump *)
 (!V HeapClo DoK c cv caps fp st cs hs w gd l e r r1 k.
     lbl c e = SOME r1 /\ TK' V HeapClo DoK c cv caps fp st cs hs w gd l r1 k ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w gd l (IJump e :: r) k) /\
 (* TK'_label *)
 (!V HeapClo DoK c cv caps fp st cs hs w gd l x r k.
     TK' V HeapClo DoK c cv caps fp st cs hs w gd l r k ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w gd l (ILabel x :: r) k) /\
 (* TK'_value *)
 (!V HeapClo DoK c cv caps fp st cs hs w l d kt kf r2 r4 k w1.
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: r4) /\ Sub w w1 /\ w1 (fp + d) /\
     KD' V HeapClo DoK c cv caps fp st cs hs w1 (OSlot d) r2 k /\ KD' V HeapClo DoK c cv caps fp st cs hs w1 (OSlot d) r4 k ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w F l (IConst d kt :: r2) k) /\
 (* TK'_do2 *)
 (!V HeapClo DoK c cv caps fp st cs hs w gd l r v rho k1.
     DoK /\ TK' V HeapClo DoK c cv caps fp st cs hs w gd l r k1 ==>
     TK' V HeapClo DoK c cv caps fp st cs hs w gd l r (KCallArgs do_name [v] [] rho :: k1)) /\
 (* KC'_ret *)
 (!V HeapClo DoK c cv caps fp st cs hs w r k.
     Sub w (\a. fp <= a) /\ RK' V HeapClo DoK fp st cs hs k ==>
     KC' V HeapClo DoK c cv caps fp st cs hs w DRet r k) /\
 (* KC'_slot *)
 (!V HeapClo DoK c cv caps fp st cs hs w d r k.
     w (fp + d) /\ KD' V HeapClo DoK c cv caps fp st cs hs w (OSlot d) r k ==>
     KC' V HeapClo DoK c cv caps fp st cs hs w (DSlot d) r k) /\
 (* RK'_top *)
 (!V HeapClo DoK fp st.
     RK' V HeapClo DoK fp st [] [] []) /\
 (* RK'_call *)
 (!V HeapClo DoK fp st c cv caps r d a cs hs k w.
     a <= fp /\ Above (fp - a) a w /\
     CCtx HeapClo c cv caps (fp - a) st /\ (cv = [] \/ ~ w (fp - a + 1)) /\
     KD' V HeapClo DoK c cv caps (fp - a) st cs hs w (OSlot d) r k /\ w (fp - a + d) ==>
     RK' V HeapClo DoK fp st (Cont c r d a :: cs) hs k) /\
 (* RK'_do2 *)
 (!V HeapClo DoK fp st cs hs v rho k1.
     DoK /\ RK' V HeapClo DoK fp st cs hs k1 ==> RK' V HeapClo DoK fp st cs hs (KCallArgs do_name [v] [] rho :: k1))
End

val goals = [
 ("pmapx_pmap", ``!p q. pmap p = SOME q ==> pmapx p = SOME q``),
 ("frame_prim_pmap", ``!c p q ops. pmap p = SOME q ==> frame_prim c q ops = pguard c q ops``),
 ("trap_has_handler", ``!V HC DK.
 (!c cv caps fp st cs hs w opnd r k. KD' V HC DK c cv caps fp st cs hs w opnd r k ==>
   !h rho k1. k = KTrap h rho :: k1 ==> hs <> []) /\
 (!c cv caps fp st cs hs w gd l r k. TK' V HC DK c cv caps fp st cs hs w gd l r k ==>
   !h rho k1. k = KTrap h rho :: k1 ==> hs <> []) /\
 (!c cv caps fp st cs hs w dst r k. KC' V HC DK c cv caps fp st cs hs w dst r k ==>
   !h rho k1. k = KTrap h rho :: k1 ==> hs <> []) /\
 (!fp st cs hs k. RK' V HC DK fp st cs hs k ==> !h rho k1. k = KTrap h rho :: k1 ==> hs <> [])``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitEmitKont.JitEmitKont." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEmitKont.JitEmitKont." goals;
val _ = export_theory();
