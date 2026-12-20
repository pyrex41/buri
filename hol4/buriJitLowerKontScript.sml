open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     buriJitBytecodeTheory buriJitMachineTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriKLControlTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitLowerKont";

Definition slotv_def:
 slotv (st:jitval trie) a = tget (skey a) st
End
Definition MEnv_def:
 MEnv fp st (g:env) rho <=>
   !x s. lookup x g = SOME s ==> ?v v'.
     lookup x rho = SOME v /\ slotv st (fp+s) = SOME v' /\ VR v v'
End
Definition EnvBelow_def:
 EnvBelow (g:env) top <=> !x s. lookup x g = SOME s ==> s < top
End
Definition Prot_def:
 Prot (g:env) fp w <=> !x s. lookup x g = SOME s ==> ~w (fp+s)
End
Definition Above_def:
 Above (fp:num) top w <=> !a. fp+top <= a ==> w a
End
Definition Sub_def:
 Sub (w:num -> bool) w1 <=> !a. w a ==> w1 a
End
Definition read_o_def:
 read_o c fp st opnd = case opnd of
   OSlot s => slotv st (fp+s)
 | OConst k => konst c k
End
Definition o_safe_def:
 o_safe fp w opnd = case opnd of OSlot s => ~w (fp+s) | OConst _ => T
End
Definition o_below_def:
 o_below top opnd = case opnd of OSlot s => s < top | OConst _ => T
End
Inductive DoneR:
 (!c fp st. DoneR c fp st [] []) /\
 (!c fp st v v' opnd vs os.
   read_o c fp st opnd = SOME v' /\ VR v v' /\ DoneR c fp st vs os ==>
   DoneR c fp st (v::vs) (opnd::os))
End
Inductive ArgsAt:
 (!st a. ArgsAt st a []) /\
 (!st a v v' vs. slotv st a = SOME v' /\ VR v v' /\ ArgsAt st (a+1) vs ==>
   ArgsAt st a (v::vs))
End
Definition loc_def:
 (loc [] (i:num) = i) /\
 (loc ((s,t)::ms) i = if s = i then t else loc ms i)
End
Inductive ParamAt:
 (!fp st ms i. ParamAt fp st ms i []) /\
 (!fp st ms i v v' vs.
   slotv st (fp + loc ms i) = SOME v' /\ VR v v' /\ ParamAt fp st ms (i+1) vs ==>
   ParamAt fp st ms i (v::vs))
End

Inductive KD:
 (* KD_ret *)
 (!c fp st cs w opnd r k.
     Sub w (\a. fp <= a) /\ RK fp st cs k ==>
     KD c fp st cs w opnd (IReturn opnd :: r) k) /\
 (* KD_jump *)
 (!c fp st cs w opnd e r r1 k.
     lbl c e = SOME r1 /\ KD c fp st cs w opnd r1 k ==>
     KD c fp st cs w opnd (IJump e :: r) k) /\
 (* KD_label *)
 (!c fp st cs w opnd l r k.
     KD c fp st cs w opnd r k ==>
     KD c fp st cs w opnd (ILabel l :: r) k) /\
 (* KD_let *)
 (!c fp st cs w d r x b rho k1 g top dst r2 w1.
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g top /\ d < top /\
     Comp c ((x, d) :: g) top b dst r r2 /\ Sub w w1 /\ Above fp top w1 /\
     KC c fp st cs w1 dst r2 k1 ==>
     KD c fp st cs w (OSlot d) r (KLet x b rho :: k1)) /\
 (* KD_lett *)
 (!c fp st cs w d r x b rho k1 g top l r2 w1.
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g top /\ d < top /\
     CompT c ((x, d) :: g) top b l r r2 /\ Sub w w1 /\ Above fp top w1 /\
     TK c fp st cs w1 T l r2 k1 ==>
     KD c fp st cs w (OSlot d) r (KLet x b rho :: k1)) /\
 (* KD_test *)
 (!c fp st cs w opnd l r k.
     TK c fp st cs w T l r k ==>
     KD c fp st cs w opnd (IJumpIfFalse opnd l :: r) k) /\
 (* KD_prim *)
 (!c fp st cs w opnd r f p q vals es rho k1 g top ops dops d r1 w1.
     prim_of_name f = SOME p /\ pmap p = SOME q /\
     (LENGTH vals + 1 + LENGTH es) = prim_arity p /\
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g top /\
     CompOps c g top es ops r (IPrim d q (REVERSE dops ++ (opnd :: ops)) :: r1) /\
     pguard c q (REVERSE dops ++ (opnd :: ops)) = T /\ DoneR c fp st vals dops /\ EVERY (o_safe fp w) dops /\
     EVERY (o_below top) dops /\ o_below top opnd /\
     Sub w w1 /\ Above fp top w1 /\ w1 (fp + d) /\ KD c fp st cs w1 (OSlot d) r1 k1 ==>
     KD c fp st cs w opnd r (KCallArgs f vals es rho :: k1)) /\
 (* KD_call *)
 (!c fp st cs w r f vals es rho k1 g a s d n i r1 w1.
     not_prim_name f /\ s = a + 2 + (LENGTH vals) /\
     n = (LENGTH vals + 1 + LENGTH es) /\
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g (s + 1) /\
     CompW c g (s + 1) es r (i :: r1) /\ call_instr i d a (lower_sym f) n /\
     ArgsAt st (fp + a + 2) (REVERSE vals) /\ Sub w (\x. fp + s <= x) /\
     Sub w w1 /\ Above fp a w1 /\ w1 (fp + d) /\ KD c fp st cs w1 (OSlot d) r1 k1 ==>
     KD c fp st cs w (OSlot s) r (KCallArgs f vals es rho :: k1)) /\
 (* KD_tail *)
 (!c fp st cs w opnd r f vals es rho k1 g s t t0 ms n i r1.
     not_prim_name f /\ s = 2 + (LENGTH vals) /\
     n = (LENGTH vals + 1 + LENGTH es) /\ n + 2 <= t0 /\ t0 <= t /\
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g t /\
     CompTA c g (s + 1) t es ms r (i :: r1) /\ tail_instr i 0 (lower_sym f) n /\
     opnd = OSlot (loc ms s) /\ loc ms s < t /\
     EVERY (\m. 2 <= FST m /\ FST m < s + 1 /\ n + 2 <= SND m /\ SND m < t) ms /\ ALL_DISTINCT (MAP FST ms) /\
     (!j. 2 <= j /\ j < s ==> loc ms j = j \/ n + 2 <= loc ms j /\ loc ms j < t0) /\
     ParamAt fp st ms 2 (REVERSE vals) /\
     Sub w (\x. x = fp + s \/ fp + t0 <= x) /\ RK fp st cs k1 ==>
     KD c fp st cs w opnd r (KCallArgs f vals es rho :: k1)) /\
 (* TK_if *)
 (!c fp st cs w l r a b rho k1 g top dst r2 r3 r4 w1.
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g top /\
     Comp c g top a dst r r2 /\ lbl c l = SOME r3 /\ Comp c g top b dst r3 r4 /\
     Sub w w1 /\ Above fp top w1 /\ KC c fp st cs w1 dst r2 k1 /\ KC c fp st cs w1 dst r4 k1 ==>
     TK c fp st cs w T l r (KIf a b rho :: k1)) /\
 (* TK_cond *)
 (!c fp st cs w l r a rest rho k1 g top dst r2 r3 r4 w1.
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g top /\
     Comp c g top a dst r r2 /\ lbl c l = SOME r3 /\ Comp c g top (ECond rest) dst r3 r4 /\
     Sub w w1 /\ Above fp top w1 /\ KC c fp st cs w1 dst r2 k1 /\ KC c fp st cs w1 dst r4 k1 ==>
     TK c fp st cs w T l r (KCond a rest rho :: k1)) /\
 (* TK_and *)
 (!c fp st cs w gd l r y rho k1 g top r2 w1.
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g top /\
     CompT c g top y l r r2 /\ Sub w w1 /\ Above fp top w1 /\
     TK c fp st cs w1 gd l r2 k1 ==>
     TK c fp st cs w T l r (KAnd y rho :: k1)) /\
 (* TK_andr *)
 (!c fp st cs w gd l r k1 w1.
     Sub w w1 /\ TK c fp st cs w1 gd l r k1 ==>
     TK c fp st cs w T l r (KAndR :: k1)) /\
 (* TK_or *)
 (!c fp st cs w gd l nx r1 y rho k1 g top r2 r3 w1.
     MEnv fp st g rho /\ Prot g fp w /\ EnvBelow g top /\
     lbl c nx = SOME r2 /\ CompT c g top y l r2 r3 /\ Sub w w1 /\ Above fp top w1 /\
     TK c fp st cs w1 gd l r3 k1 /\ TK c fp st cs w1 gd l r1 k1 ==>
     TK c fp st cs w T nx r1 (KOr y rho :: k1)) /\
 (* TK_orr *)
 (!c fp st cs w gd l r k1 w1.
     Sub w w1 /\ TK c fp st cs w1 gd l r k1 ==>
     TK c fp st cs w T l r (KOrR :: k1)) /\
 (* TK_jump *)
 (!c fp st cs w gd l e r r1 k.
     lbl c e = SOME r1 /\ TK c fp st cs w gd l r1 k ==>
     TK c fp st cs w gd l (IJump e :: r) k) /\
 (* TK_label *)
 (!c fp st cs w gd l x r k.
     TK c fp st cs w gd l r k ==>
     TK c fp st cs w gd l (ILabel x :: r) k) /\
 (* TK_value *)
 (!c fp st cs w l d kt kf r2 r4 k w1.
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: r4) /\ Sub w w1 /\ w1 (fp + d) /\
     KD c fp st cs w1 (OSlot d) r2 k /\ KD c fp st cs w1 (OSlot d) r4 k ==>
     TK c fp st cs w F l (IConst d kt :: r2) k) /\
 (* KC_ret *)
 (!c fp st cs w r k.
     Sub w (\a. fp <= a) /\ RK fp st cs k ==>
     KC c fp st cs w DRet r k) /\
 (* KC_slot *)
 (!c fp st cs w d r k.
     w (fp + d) /\ KD c fp st cs w (OSlot d) r k ==>
     KC c fp st cs w (DSlot d) r k) /\
 (* RK_top *)
 (!fp st.
     RK fp st [] []) /\
 (* RK_call *)
 (!fp st c r d a cs k w.
     a <= fp /\ Above (fp - a) a w /\
     KD c (fp - a) st cs w (OSlot d) r k /\ w (fp - a + d) ==>
     RK fp st (Cont c r d a :: cs) k)
End

val goals = [
 ("skey_inj", ``!a b. skey a = skey b ==> a = b``),
 ("slotv_same", ``!st a v. slotv (tset (skey a) v st) a = SOME v``),
 ("slotv_other", ``!st a b v. a <> b ==> slotv (tset (skey b) v st) a = slotv st a``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitLowerKont.JitLowerKont." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitLowerKont.JitLowerKont." goals;
val _ = export_theory();
