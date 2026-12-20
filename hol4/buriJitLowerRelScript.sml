open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriJitBytecodeTheory buriJitMachineTheory
     buriJitFloatTheory buriJitDisplayTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory;
val _ = new_theory "buriJitLowerRel";

(* rocq/JitLowerRel.v. KL code points are naturals, whereas JIT text
   retains the binary representation used by the symbol codec. *)
Definition lower_sym_def:
 lower_sym x = sym_of_text (MAP binary_of_num x)
End

Inductive VR:
 (!z. VR (VNum (NInt z)) (VFix z)) /\
 (!b. VR (VNum (NFloat b)) (VReal b)) /\
 (!s. VR (buriKLValue$VSym s) (buriJitMachine$VSym (lower_sym s))) /\
 (!b. VR (buriKLValue$VBool b) (buriJitMachine$VBool b)) /\
 (!txt. VR (buriKLValue$VStr txt) (buriJitMachine$VStr (MAP binary_of_num txt))) /\
 (VR buriKLValue$VNil buriJitMachine$VNil) /\
 (!a a' d d'. VR a a' /\ VR d d' ==> VR (VCons a d) (VPair a' d'))
End

Definition lit_val_def:
 lit_val e = case e of
   ENum n => SOME (VNum n)
 | EStr txt => SOME (buriKLValue$VStr txt)
 | ESym s => SOME (buriKLValue$VSym s)
 | EBool b => SOME (buriKLValue$VBool b)
 | ENil => SOME buriKLValue$VNil
 | _ => NONE
End
Definition pmap_def:
 pmap p = case p of
   buriKLSyntax$PAdd => SOME buriJitMachine$PAdd
 | buriKLSyntax$PSub => SOME buriJitMachine$PSub
 | buriKLSyntax$PMul => SOME buriJitMachine$PMul
 | buriKLSyntax$PGt => SOME buriJitMachine$PGt
 | buriKLSyntax$PLt => SOME buriJitMachine$PLt
 | buriKLSyntax$PGe => SOME buriJitMachine$PGe
 | buriKLSyntax$PLe => SOME buriJitMachine$PLe
 | buriKLSyntax$PCons => SOME buriJitMachine$PCons
 | buriKLSyntax$PHd => SOME buriJitMachine$PHd
 | buriKLSyntax$PTl => SOME buriJitMachine$PTl
 | buriKLSyntax$PConsP => SOME buriJitMachine$PConsp
 | buriKLSyntax$PNumberP => SOME buriJitMachine$PNumberp
 | buriKLSyntax$PStringP => SOME buriJitMachine$PStringp
 | buriKLSyntax$PEqual => SOME buriJitMachine$PEq
 | _ => NONE
End
Definition prim_of_name_def:
 prim_of_name f = FIND (\p. buriKLSyntax$text_eqb f (buriKLSyntax$of_string (prim_name p))) all_prims
End

Type env = “:((num list) # num) list”
Definition slot_is_def:
 slot_is opt (s:num) = case opt of SOME x => x = s | NONE => F
End
(* Remove shadowed entries too when the visible binding is killed. *)
Definition kill_def:
 kill s (g:env) = FILTER (\p. ~slot_is (lookup (FST p) g) s) g
End
Definition bind_def:
 (bind [] (s:num) = ([]:env)) /\
 (bind (p::ps) s = (p,s)::bind ps (s+1))
End

Datatype:
 dest = DSlot num | DRet
End
Definition call_instr_def:
 call_instr i d a f n <=> i = ICall d a f n \/ i = ICallSealed d a f n
End
Definition tail_instr_def:
 tail_instr i a f n <=> i = ITail a f n \/ i = ITailSealed a f n
End
Definition not_prim_name_def:
 not_prim_name f <=> prim_of_name f = NONE
End
Definition ins_def:
 ins c = code_ins c
End
Definition konst_def:
 konst c k = nth_opt (code_consts c) k
End
Definition lbl_def:
 lbl c l = find_label l (ins c)
End
Definition eq_safe_val_def:
 eq_safe_val w = case w of
   VFix _ => T | buriJitMachine$VStr _ => T | buriJitMachine$VSym _ => T
 | buriJitMachine$VBool _ => T | buriJitMachine$VNil => T
 | VReal b => ~is_nan b | _ => F
End
Definition eq_safe_op_def:
 eq_safe_op c opnd = case opnd of
   OConst k => (case konst c k of SOME w => eq_safe_val w | NONE => F)
 | OSlot _ => F
End
Definition pguard_def:
 pguard c q ops = case q of PEq => EXISTS (eq_safe_op c) ops | _ => T
End

Inductive Comp:
 (* C_lit *)
 (!c g top e v v' d k r.
     lit_val e = SOME v /\ konst c k = SOME v' /\ VR v v' ==>
     Comp c g top e (DSlot d) (IConst d k :: r) r) /\
 (* C_move *)
 (!c g top x s d r.
     lookup x g = SOME s /\ s <> d ==>
     Comp c g top (EVar x) (DSlot d) (IMove d s :: r) r) /\
 (* C_same *)
 (!c g top x d r.
     lookup x g = SOME d ==> Comp c g top (EVar x) (DSlot d) r r) /\
 (* C_prim *)
 (!c g top f p q args ops d r r'.
     prim_of_name f = SOME p /\ pmap p = SOME q /\ LENGTH args = prim_arity p /\ args <> [] /\
     CompOps c g top args ops r (IPrim d q ops :: r') /\ pguard c q ops = T ==>
     Comp c g top (ECall f args) (DSlot d) r r') /\
 (* C_let *)
 (!c g top x a b dst r r1 r'.
     Comp c g (top + 1) a (DSlot top) r r1 /\
     Comp c ((x, top) :: g) (top + 1) b dst r1 r' ==> Comp c g top (ELet x a b) dst r r') /\
 (* C_alias *)
 (!c g top x y s b dst r r'.
     lookup y g = SOME s /\
     Comp c ((x, s) :: g) top b dst r r' ==> Comp c g top (ELet x (EVar y) b) dst r r') /\
 (* C_if_slot *)
 (!c g top tt a b d l e0 r r1 r3 r'.
     CompT c g top tt l r r1 /\
     Comp c g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) /\ lbl c l = SOME r3 /\
     Comp c g top b (DSlot d) r3 (ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     Comp c g top (EIf tt a b) (DSlot d) r r') /\
 (* C_if_ret *)
 (!c g top tt a b l r r1 r3 r'.
     CompT c g top tt l r r1 /\
     Comp c g top a DRet r1 (ILabel l :: r3) /\ lbl c l = SOME r3 /\ Comp c g top b DRet r3 r' ==>
     Comp c g top (EIf tt a b) DRet r r') /\
 (* C_cond_nil *)
 (!c g top d r.
     Comp c g top (ECond []) (DSlot d) (IPrim d PRaiseCond [] :: r) r) /\
 (* C_cond_true *)
 (!c g top x rest dst r r'.
     Comp c g top x dst r r' ==>
     Comp c g top (ECond ((EBool T, x) :: rest)) dst r r') /\
 (* C_cond_slot *)
 (!c g top tt a rest d l e0 r r1 r3 r'.
     CompT c g top tt l r r1 /\
     Comp c g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) /\ lbl c l = SOME r3 /\
     Comp c g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     Comp c g top (ECond ((tt, a) :: rest)) (DSlot d) r r') /\
 (* C_cond_ret *)
 (!c g top tt a rest l r r1 r3 r'.
     CompT c g top tt l r r1 /\
     Comp c g top a DRet r1 (ILabel l :: r3) /\ lbl c l = SOME r3 /\ Comp c g top (ECond rest) DRet r3 r' ==>
     Comp c g top (ECond ((tt, a) :: rest)) DRet r r') /\
 (* C_type *)
 (!c g top e dst r r'.
     Comp c g top e dst r r' ==> Comp c g top (EType e) dst r r') /\
 (* C_and *)
 (!c g top x y d l e0 kt kf r r1 r'.
     CompT c g top x l r r1 /\
     CompT c g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     Comp c g top (EAnd x y) (DSlot d) r r') /\
 (* C_or *)
 (!c g top x y d l nx th e0 kt kf r r2 r'.
     CompT c g top x nx r (IJump th :: ILabel nx :: r2) /\
     lbl c nx = SOME r2 /\
     CompT c g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     lbl c th = SOME (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     Comp c g top (EOr x y) (DSlot d) r r') /\
 (* C_ret *)
 (!c g top e opnd top2 r r'.
     CompOp c g top e opnd top2 r (IReturn opnd :: r') ==> Comp c g top e DRet r r') /\
 (* C_call *)
 (!c g top f args d n i r r'.
     not_prim_name f /\ n = (LENGTH args) /\
     CompW c g (top + 2) args r (i :: r') /\ call_instr i d top (lower_sym f) n ==>
     Comp c g top (ECall f args) (DSlot d) r r') /\
 (* C_tail *)
 (!c g top f args n tt i r r'.
     not_prim_name f /\ n = (LENGTH args) /\
     n + 2 <= tt /\ top <= tt /\ CompTA c g 2 tt args [] r (i :: r') /\
     tail_instr i 0 (lower_sym f) n ==>
     Comp c g top (ECall f args) DRet r r') /\
 (* C_chain *)
 (!c g top f a e v v' k d r r'.
     prim_of_name f = SOME buriKLSyntax$PCons /\
     lit_val a = SOME v /\ konst c k = SOME v' /\ VR v v' /\
     Comp c g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     Comp c g top (ECall f [a; e]) (DSlot d) r r') /\
 (* T_leaf *)
 (!c g top e opnd top2 l r r'.
     CompOp c g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==> CompT c g top e l r r') /\
 (* T_and *)
 (!c g top x y l r r1 r'.
     CompT c g top x l r r1 /\ CompT c g top y l r1 r' ==> CompT c g top (EAnd x y) l r r') /\
 (* T_or *)
 (!c g top x y l nx th r r2 r'.
     CompT c g top x nx r (IJump th :: ILabel nx :: r2) /\
     lbl c nx = SOME r2 /\ CompT c g top y l r2 (ILabel th :: r') /\ lbl c th = SOME r' ==>
     CompT c g top (EOr x y) l r r') /\
 (* T_let *)
 (!c g top x a b l r r1 r'.
     Comp c g (top + 1) a (DSlot top) r r1 /\
     CompT c ((x, top) :: g) (top + 1) b l r1 r' ==> CompT c g top (ELet x a b) l r r') /\
 (* T_alias *)
 (!c g top x y s b l r r'.
     lookup y g = SOME s /\
     CompT c ((x, s) :: g) top b l r r' ==> CompT c g top (ELet x (EVar y) b) l r r') /\
 (* T_type *)
 (!c g top e l r r'.
     CompT c g top e l r r' ==> CompT c g top (EType e) l r r') /\
 (* O_var *)
 (!c g top x s r.
     lookup x g = SOME s /\ s < top ==> CompOp c g top (EVar x) (OSlot s) top r r) /\
 (* O_lit *)
 (!c g top e v v' k r.
     lit_val e = SOME v /\ konst c k = SOME v' /\ VR v v' ==>
     CompOp c g top e (OConst k) top r r) /\
 (* O_val *)
 (!c g top e r r'.
     Comp c g (top + 1) e (DSlot top) r r' ==>
     CompOp c g top e (OSlot top) (top + 1) r r') /\
 (* O_type *)
 (!c g top e opnd top2 r r'.
     CompOp c g top e opnd top2 r r' ==> CompOp c g top (EType e) opnd top2 r r') /\
 (* Os_nil *)
 (!c g top r.
     CompOps c g top [] [] r r) /\
 (* Os_cons *)
 (!c g top e es opnd os top2 r r1 r'.
     CompOp c g top e opnd top2 r r1 /\
     CompOps c g top2 es os r1 r' ==> CompOps c g top (e :: es) (opnd :: os) r r') /\
 (* W_nil *)
 (!c g s r.
     CompW c g s [] r r) /\
 (* W_cons *)
 (!c g s e es r r1 r'.
     Comp c g (s + 1) e (DSlot s) r r1 /\ CompW c g (s + 1) es r1 r' ==>
     CompW c g s (e :: es) r r') /\
 (* TA_nil *)
 (!c g s tt ms r'.
     CompTA c g s tt [] ms (MAP (\m. IMove (FST m) (SND m)) ms ++ r') r') /\
 (* TA_same *)
 (!c g s tt x es ms r r'.
     lookup x g = SOME s /\ CompTA c g (s + 1) tt es ms r r' ==>
     CompTA c g s tt (EVar x :: es) ms r r') /\
 (* TA_temp *)
 (!c g s tt e es ms r r1 r'.
     Comp c g (tt + 1) e (DSlot tt) r r1 /\
     CompTA c g (s + 1) (tt + 1) es ((s, tt) :: ms) r1 r' ==> CompTA c g s tt (e :: es) ms r r') /\
 (* TA_direct *)
 (!c g s tt e es ms r r1 r'.
     Comp c g tt e (DSlot s) r r1 /\
     CompTA c (kill s g) (s + 1) tt es ms r1 r' ==> CompTA c g s tt (e :: es) ms r r')
End

Definition CompFn_def:
 CompFn c ps b <=> ?r'. Comp c (bind ps 2) (2 + LENGTH ps) b DRet (code_ins c) r'
End
val _ = export_theory();
