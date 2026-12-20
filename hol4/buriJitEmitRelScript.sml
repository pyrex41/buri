open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriJitBytecodeTheory buriJitMachineTheory
     buriJitFloatTheory buriJitDisplayTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory
     buriJitLowerRelTheory
     buriJitEmitRuleEqTheory
     buriJitEmitRuleStoreTheory
     buriJitEmitRulePrimTheory
     buriJitEmitRuleDoFoldTheory
     buriJitEmitRuleCloTheory
     buriJitEmitRuleAppTheory
     buriJitEmitRuleTrapTheory;
val _ = new_theory "buriJitEmitRel";

(* rocq/JitEmitRel.v. Take the intersection of all sextuples closed
   under the simultaneous constructors. This retains the nested family
   premises explicitly, even for families with no constructors. *)
Definition EmitClosed_def:
 EmitClosed pc pt po ps pw pa <=>
 (* C_lit *)
 (!c cv g top e v v' d k r.
     lit_val e = SOME v /\ konst c k = SOME v' /\ VR v v' ==>
     pc c cv g top e (DSlot d) (IConst d k :: r) r) /\
 (* C_move *)
 (!c cv g top x s d r.
     lookup x g = SOME s /\ s <> d ==>
     pc c cv g top (EVar x) (DSlot d) (IMove d s :: r) r) /\
 (* C_same *)
 (!c cv g top x d r.
     lookup x g = SOME d ==> pc c cv g top (EVar x) (DSlot d) r r) /\
 (* C_prim *)
 (!c cv g top f p q args ops d r r'.
     prim_of_name f = SOME p /\ pmap p = SOME q /\ LENGTH args = prim_arity p /\ args <> [] /\
     ps c cv g top args ops r (IPrim d q ops :: r') /\ pguard c q ops = T ==>
     pc c cv g top (ECall f args) (DSlot d) r r') /\
 (* C_let *)
 (!c cv g top x a b dst r r1 r'.
     pc c cv g (top + 1) a (DSlot top) r r1 /\
     pc c cv ((x, top) :: g) (top + 1) b dst r1 r' ==> pc c cv g top (ELet x a b) dst r r') /\
 (* C_alias *)
 (!c cv g top x y s b dst r r'.
     lookup y g = SOME s /\
     pc c cv ((x, s) :: g) top b dst r r' ==> pc c cv g top (ELet x (EVar y) b) dst r r') /\
 (* C_if_slot *)
 (!c cv g top tt a b d l e0 r r1 r3 r'.
     pt c cv g top tt l r r1 /\
     pc c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) /\ lbl c l = SOME r3 /\
     pc c cv g top b (DSlot d) r3 (ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     pc c cv g top (EIf tt a b) (DSlot d) r r') /\
 (* C_if_ret *)
 (!c cv g top tt a b l r r1 r3 r'.
     pt c cv g top tt l r r1 /\
     pc c cv g top a DRet r1 (ILabel l :: r3) /\ lbl c l = SOME r3 /\ pc c cv g top b DRet r3 r' ==>
     pc c cv g top (EIf tt a b) DRet r r') /\
 (* C_cond_nil *)
 (!c cv g top d r.
     pc c cv g top (ECond []) (DSlot d) (IPrim d PRaiseCond [] :: r) r) /\
 (* C_cond_true *)
 (!c cv g top x rest dst r r'.
     pc c cv g top x dst r r' ==>
     pc c cv g top (ECond ((EBool T, x) :: rest)) dst r r') /\
 (* C_cond_slot *)
 (!c cv g top tt a rest d l e0 r r1 r3 r'.
     pt c cv g top tt l r r1 /\
     pc c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) /\ lbl c l = SOME r3 /\
     pc c cv g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     pc c cv g top (ECond ((tt, a) :: rest)) (DSlot d) r r') /\
 (* C_cond_ret *)
 (!c cv g top tt a rest l r r1 r3 r'.
     pt c cv g top tt l r r1 /\
     pc c cv g top a DRet r1 (ILabel l :: r3) /\ lbl c l = SOME r3 /\ pc c cv g top (ECond rest) DRet r3 r' ==>
     pc c cv g top (ECond ((tt, a) :: rest)) DRet r r') /\
 (* C_type *)
 (!c cv g top e dst r r'.
     pc c cv g top e dst r r' ==> pc c cv g top (EType e) dst r r') /\
 (* C_and *)
 (!c cv g top x y d l e0 kt kf r r1 r'.
     pt c cv g top x l r r1 /\
     pt c cv g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     pc c cv g top (EAnd x y) (DSlot d) r r') /\
 (* C_or *)
 (!c cv g top x y d l nx th e0 kt kf r r2 r'.
     pt c cv g top x nx r (IJump th :: ILabel nx :: r2) /\
     lbl c nx = SOME r2 /\
     pt c cv g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     lbl c th = SOME (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     pc c cv g top (EOr x y) (DSlot d) r r') /\
 (* C_ret *)
 (!c cv g top e opnd top2 r r'.
     po c cv g top e opnd top2 r (IReturn opnd :: r') ==> pc c cv g top e DRet r r') /\
 (* C_call *)
 (!c cv g top f args d n i r r'.
     not_prim_name f /\ n = (LENGTH args) /\
     pw c cv g (top + 2) args r (i :: r') /\ call_instr i d top (lower_sym f) n ==>
     pc c cv g top (ECall f args) (DSlot d) r r') /\
 (* C_tail *)
 (!c cv g top f args n tt i r r'.
     not_prim_name f /\ n = (LENGTH args) /\
     n + 2 <= tt /\ top <= tt /\ pa c cv g 2 tt args [] r (i :: r') /\
     tail_instr i 0 (lower_sym f) n ==>
     pc c cv g top (ECall f args) DRet r r') /\
 (* C_chain *)
 (!c cv g top f a e v v' k d r r'.
     prim_of_name f = SOME buriKLSyntax$PCons /\
     lit_val a = SOME v /\ konst c k = SOME v' /\ VR v v' /\
     pc c cv g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     pc c cv g top (ECall f [a; e]) (DSlot d) r r') /\
 (* C_Eq *)
 (!c cv g top e d r r'.
     Rule_Eq pc pt po ps pw pa c cv g top e d r r' ==>
     pc c cv g top e d r r') /\
 (* C_Store *)
 (!c cv g top e d r r'.
     Rule_Store pc pt po ps pw pa c cv g top e d r r' ==>
     pc c cv g top e d r r') /\
 (* C_Prim *)
 (!c cv g top e d r r'.
     Rule_Prim pc pt po ps pw pa c cv g top e d r r' ==>
     pc c cv g top e d r r') /\
 (* C_DoFold *)
 (!c cv g top e d r r'.
     Rule_DoFold pc pt po ps pw pa c cv g top e d r r' ==>
     pc c cv g top e d r r') /\
 (* C_Clo *)
 (!c cv g top e d r r'.
     Rule_Clo pc pt po ps pw pa c cv g top e d r r' ==>
     pc c cv g top e d r r') /\
 (* C_App *)
 (!c cv g top e d r r'.
     Rule_App pc pt po ps pw pa c cv g top e d r r' ==>
     pc c cv g top e d r r') /\
 (* C_Trap *)
 (!c cv g top e d r r'.
     Rule_Trap pc pt po ps pw pa c cv g top e d r r' ==>
     pc c cv g top e d r r') /\
 (* T_leaf *)
 (!c cv g top e opnd top2 l r r'.
     po c cv g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==> pt c cv g top e l r r') /\
 (* T_and *)
 (!c cv g top x y l r r1 r'.
     pt c cv g top x l r r1 /\ pt c cv g top y l r1 r' ==> pt c cv g top (EAnd x y) l r r') /\
 (* T_or *)
 (!c cv g top x y l nx th r r2 r'.
     pt c cv g top x nx r (IJump th :: ILabel nx :: r2) /\
     lbl c nx = SOME r2 /\ pt c cv g top y l r2 (ILabel th :: r') /\ lbl c th = SOME r' ==>
     pt c cv g top (EOr x y) l r r') /\
 (* T_let *)
 (!c cv g top x a b l r r1 r'.
     pc c cv g (top + 1) a (DSlot top) r r1 /\
     pt c cv ((x, top) :: g) (top + 1) b l r1 r' ==> pt c cv g top (ELet x a b) l r r') /\
 (* T_alias *)
 (!c cv g top x y s b l r r'.
     lookup y g = SOME s /\
     pt c cv ((x, s) :: g) top b l r r' ==> pt c cv g top (ELet x (EVar y) b) l r r') /\
 (* T_type *)
 (!c cv g top e l r r'.
     pt c cv g top e l r r' ==> pt c cv g top (EType e) l r r') /\
 (* T_Eq *)
 (!c cv g top e l r r'.
     RuleT_Eq pc pt po ps pw pa c cv g top e l r r' ==>
     pt c cv g top e l r r') /\
 (* T_Store *)
 (!c cv g top e l r r'.
     RuleT_Store pc pt po ps pw pa c cv g top e l r r' ==>
     pt c cv g top e l r r') /\
 (* T_Prim *)
 (!c cv g top e l r r'.
     RuleT_Prim pc pt po ps pw pa c cv g top e l r r' ==>
     pt c cv g top e l r r') /\
 (* T_DoFold *)
 (!c cv g top e l r r'.
     RuleT_DoFold pc pt po ps pw pa c cv g top e l r r' ==>
     pt c cv g top e l r r') /\
 (* T_Clo *)
 (!c cv g top e l r r'.
     RuleT_Clo pc pt po ps pw pa c cv g top e l r r' ==>
     pt c cv g top e l r r') /\
 (* T_App *)
 (!c cv g top e l r r'.
     RuleT_App pc pt po ps pw pa c cv g top e l r r' ==>
     pt c cv g top e l r r') /\
 (* T_Trap *)
 (!c cv g top e l r r'.
     RuleT_Trap pc pt po ps pw pa c cv g top e l r r' ==>
     pt c cv g top e l r r') /\
 (* O_var *)
 (!c cv g top x s r.
     lookup x g = SOME s /\ s < top ==> po c cv g top (EVar x) (OSlot s) top r r) /\
 (* O_lit *)
 (!c cv g top e v v' k r.
     lit_val e = SOME v /\ konst c k = SOME v' /\ VR v v' ==>
     po c cv g top e (OConst k) top r r) /\
 (* O_val *)
 (!c cv g top e r r'.
     pc c cv g (top + 1) e (DSlot top) r r' ==>
     po c cv g top e (OSlot top) (top + 1) r r') /\
 (* O_type *)
 (!c cv g top e opnd top2 r r'.
     po c cv g top e opnd top2 r r' ==> po c cv g top (EType e) opnd top2 r r') /\
 (* O_Eq *)
 (!c cv g top e opnd top2 r r'.
     RuleO_Eq pc pt po ps pw pa c cv g top e opnd top2 r r' ==>
     po c cv g top e opnd top2 r r') /\
 (* O_Store *)
 (!c cv g top e opnd top2 r r'.
     RuleO_Store pc pt po ps pw pa c cv g top e opnd top2 r r' ==>
     po c cv g top e opnd top2 r r') /\
 (* O_Prim *)
 (!c cv g top e opnd top2 r r'.
     RuleO_Prim pc pt po ps pw pa c cv g top e opnd top2 r r' ==>
     po c cv g top e opnd top2 r r') /\
 (* O_DoFold *)
 (!c cv g top e opnd top2 r r'.
     RuleO_DoFold pc pt po ps pw pa c cv g top e opnd top2 r r' ==>
     po c cv g top e opnd top2 r r') /\
 (* O_Clo *)
 (!c cv g top e opnd top2 r r'.
     RuleO_Clo pc pt po ps pw pa c cv g top e opnd top2 r r' ==>
     po c cv g top e opnd top2 r r') /\
 (* O_App *)
 (!c cv g top e opnd top2 r r'.
     RuleO_App pc pt po ps pw pa c cv g top e opnd top2 r r' ==>
     po c cv g top e opnd top2 r r') /\
 (* O_Trap *)
 (!c cv g top e opnd top2 r r'.
     RuleO_Trap pc pt po ps pw pa c cv g top e opnd top2 r r' ==>
     po c cv g top e opnd top2 r r') /\
 (* Os_nil *)
 (!c cv g top r.
     ps c cv g top [] [] r r) /\
 (* Os_cons *)
 (!c cv g top e es opnd os top2 r r1 r'.
     po c cv g top e opnd top2 r r1 /\
     ps c cv g top2 es os r1 r' ==> ps c cv g top (e :: es) (opnd :: os) r r') /\
 (* W_nil *)
 (!c cv g s r.
     pw c cv g s [] r r) /\
 (* W_cons *)
 (!c cv g s e es r r1 r'.
     pc c cv g (s + 1) e (DSlot s) r r1 /\ pw c cv g (s + 1) es r1 r' ==>
     pw c cv g s (e :: es) r r') /\
 (* TA_nil *)
 (!c cv g s tt ms r'.
     pa c cv g s tt [] ms (MAP (\m. IMove (FST m) (SND m)) ms ++ r') r') /\
 (* TA_same *)
 (!c cv g s tt x es ms r r'.
     lookup x g = SOME s /\ pa c cv g (s + 1) tt es ms r r' ==>
     pa c cv g s tt (EVar x :: es) ms r r') /\
 (* TA_temp *)
 (!c cv g s tt e es ms r r1 r'.
     pc c cv g (tt + 1) e (DSlot tt) r r1 /\
     pa c cv g (s + 1) (tt + 1) es ((s, tt) :: ms) r1 r' ==> pa c cv g s tt (e :: es) ms r r') /\
 (* TA_direct *)
 (!c cv g s tt e es ms r r1 r'.
     pc c cv g tt e (DSlot s) r r1 /\
     pa c cv (kill s g) (s + 1) tt es ms r1 r' ==> pa c cv g s tt (e :: es) ms r r')
End

Definition EmitComp_def:
 EmitComp c cv g top e d r r' <=>
   !pc pt po ps pw pa. EmitClosed pc pt po ps pw pa ==> pc c cv g top e d r r'
End

Definition EmitCompT_def:
 EmitCompT c cv g top e l r r' <=>
   !pc pt po ps pw pa. EmitClosed pc pt po ps pw pa ==> pt c cv g top e l r r'
End

Definition EmitCompOp_def:
 EmitCompOp c cv g top e opnd top2 r r' <=>
   !pc pt po ps pw pa. EmitClosed pc pt po ps pw pa ==> po c cv g top e opnd top2 r r'
End

Definition EmitCompOps_def:
 EmitCompOps c cv g top es os r r' <=>
   !pc pt po ps pw pa. EmitClosed pc pt po ps pw pa ==> ps c cv g top es os r r'
End

Definition EmitCompW_def:
 EmitCompW c cv g s es r r' <=>
   !pc pt po ps pw pa. EmitClosed pc pt po ps pw pa ==> pw c cv g s es r r'
End

Definition EmitCompTA_def:
 EmitCompTA c cv g s tt es ms r r' <=>
   !pc pt po ps pw pa. EmitClosed pc pt po ps pw pa ==> pa c cv g s tt es ms r r'
End

Definition EmitCompFn_def:
 EmitCompFn c ps b <=>
   ?r'. EmitComp c [] (bind ps 2) (2 + LENGTH ps) b DRet (code_ins c) r'
End

Definition CloOK_def:
 CloOK nc cv ps b <=>
   code_arity nc = LENGTH ps /\ code_entry nc = NONE /\
   ?r'. EmitComp nc cv (bind ps 2) (2 + LENGTH ps) b DRet (code_ins nc) r'
End

(* Project each principle from the same telescope of cases. These are
   closed term constructions only. No theorem is introduced. *)
fun emitPrinciples names tm =
 let val (vs,body) = strip_forall tm
     val (cases,ends) = strip_imp body
     fun takeEnds 1 t = [t]
       | takeEnds n t = let val (a,b) = dest_conj t
                        in a :: takeEnds (n-1) b end
     val results = takeEnds (length names) ends
 in ListPair.mapEq (fn (id,res) =>
      (id,list_mk_forall(vs,list_mk_imp(cases,res)))) (names,results)
 end;

val indGoals = emitPrinciples
  ["Comp_ind'", "CompT_ind'", "CompOp_ind'", "CompOps_ind'", "CompW_ind'", "CompTA_ind'"]
  ``!PC PT PO PS PW PA.
   (* C_lit *)
   (!c cv g top e v v' d k r.
     lit_val e = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     PC c cv g top e (DSlot d) (IConst d k :: r) r) ==>
   (* C_move *)
   (!c cv g top x s d r.
     lookup x g = SOME s ==>
     s <> d ==>
     PC c cv g top (EVar x) (DSlot d) (IMove d s :: r) r) ==>
   (* C_same *)
   (!c cv g top x d r.
     lookup x g = SOME d ==>
     PC c cv g top (EVar x) (DSlot d) r r) ==>
   (* C_prim *)
   (!c cv g top f p q args ops d r r'.
     prim_of_name f = SOME p ==>
     pmap p = SOME q ==>
     LENGTH args = prim_arity p ==>
     args <> [] ==>
     EmitCompOps c cv g top args ops r (IPrim d q ops :: r') ==>
     PS c cv g top args ops r (IPrim d q ops :: r') ==>
     pguard c q ops = T ==>
     PC c cv g top (ECall f args) (DSlot d) r r') ==>
   (* C_let *)
   (!c cv g top x a b dst r r1 r'.
     EmitComp c cv g (top + 1) a (DSlot top) r r1 ==>
     PC c cv g (top + 1) a (DSlot top) r r1 ==>
     EmitComp c cv ((x, top) :: g) (top + 1) b dst r1 r' ==>
     PC c cv ((x, top) :: g) (top + 1) b dst r1 r' ==>
     PC c cv g top (ELet x a b) dst r r') ==>
   (* C_alias *)
   (!c cv g top x y s b dst r r'.
     lookup y g = SOME s ==>
     EmitComp c cv ((x, s) :: g) top b dst r r' ==>
     PC c cv ((x, s) :: g) top b dst r r' ==>
     PC c cv g top (ELet x (EVar y) b) dst r r') ==>
   (* C_if_slot *)
   (!c cv g top tt a b d l e0 r r1 r3 r'.
     EmitCompT c cv g top tt l r r1 ==>
     PT c cv g top tt l r r1 ==>
     EmitComp c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     PC c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     EmitComp c cv g top b (DSlot d) r3 (ILabel e0 :: r') ==>
     PC c cv g top b (DSlot d) r3 (ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (EIf tt a b) (DSlot d) r r') ==>
   (* C_if_ret *)
   (!c cv g top tt a b l r r1 r3 r'.
     EmitCompT c cv g top tt l r r1 ==>
     PT c cv g top tt l r r1 ==>
     EmitComp c cv g top a DRet r1 (ILabel l :: r3) ==>
     PC c cv g top a DRet r1 (ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     EmitComp c cv g top b DRet r3 r' ==>
     PC c cv g top b DRet r3 r' ==>
     PC c cv g top (EIf tt a b) DRet r r') ==>
   (* C_cond_nil *)
   (!c cv g top d r.
     PC c cv g top (ECond []) (DSlot d) (IPrim d PRaiseCond [] :: r) r) ==>
   (* C_cond_true *)
   (!c cv g top x rest dst r r'.
     EmitComp c cv g top x dst r r' ==>
     PC c cv g top x dst r r' ==>
     PC c cv g top (ECond ((EBool T, x) :: rest)) dst r r') ==>
   (* C_cond_slot *)
   (!c cv g top tt a rest d l e0 r r1 r3 r'.
     EmitCompT c cv g top tt l r r1 ==>
     PT c cv g top tt l r r1 ==>
     EmitComp c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     PC c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     EmitComp c cv g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') ==>
     PC c cv g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (ECond ((tt, a) :: rest)) (DSlot d) r r') ==>
   (* C_cond_ret *)
   (!c cv g top tt a rest l r r1 r3 r'.
     EmitCompT c cv g top tt l r r1 ==>
     PT c cv g top tt l r r1 ==>
     EmitComp c cv g top a DRet r1 (ILabel l :: r3) ==>
     PC c cv g top a DRet r1 (ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     EmitComp c cv g top (ECond rest) DRet r3 r' ==>
     PC c cv g top (ECond rest) DRet r3 r' ==>
     PC c cv g top (ECond ((tt, a) :: rest)) DRet r r') ==>
   (* C_type *)
   (!c cv g top e dst r r'.
     EmitComp c cv g top e dst r r' ==>
     PC c cv g top e dst r r' ==>
     PC c cv g top (EType e) dst r r') ==>
   (* C_and *)
   (!c cv g top x y d l e0 kt kf r r1 r'.
     EmitCompT c cv g top x l r r1 ==>
     PT c cv g top x l r r1 ==>
     EmitCompT c cv g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     PT c cv g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     konst c kt = SOME (buriJitMachine$VBool T) ==>
     konst c kf = SOME (buriJitMachine$VBool F) ==>
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (EAnd x y) (DSlot d) r r') ==>
   (* C_or *)
   (!c cv g top x y d l nx th e0 kt kf r r2 r'.
     EmitCompT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     PT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     lbl c nx = SOME r2 ==>
     EmitCompT c cv g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     PT c cv g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     lbl c th = SOME (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     konst c kt = SOME (buriJitMachine$VBool T) ==>
     konst c kf = SOME (buriJitMachine$VBool F) ==>
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (EOr x y) (DSlot d) r r') ==>
   (* C_ret *)
   (!c cv g top e opnd top2 r r'.
     EmitCompOp c cv g top e opnd top2 r (IReturn opnd :: r') ==>
     PO c cv g top e opnd top2 r (IReturn opnd :: r') ==>
     PC c cv g top e DRet r r') ==>
   (* C_call *)
   (!c cv g top f args d n i r r'.
     not_prim_name f ==>
     n = (LENGTH args) ==>
     EmitCompW c cv g (top + 2) args r (i :: r') ==>
     PW c cv g (top + 2) args r (i :: r') ==>
     call_instr i d top (lower_sym f) n ==>
     PC c cv g top (ECall f args) (DSlot d) r r') ==>
   (* C_tail *)
   (!c cv g top f args n tt i r r'.
     not_prim_name f ==>
     n = (LENGTH args) ==>
     n + 2 <= tt ==>
     top <= tt ==>
     EmitCompTA c cv g 2 tt args [] r (i :: r') ==>
     PA c cv g 2 tt args [] r (i :: r') ==>
     tail_instr i 0 (lower_sym f) n ==>
     PC c cv g top (ECall f args) DRet r r') ==>
   (* C_chain *)
   (!c cv g top f a e v v' k d r r'.
     prim_of_name f = SOME buriKLSyntax$PCons ==>
     lit_val a = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     EmitComp c cv g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     PC c cv g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     PC c cv g top (ECall f [a; e]) (DSlot d) r r') ==>
   (!c cv g top e d r r'.
     Rule_Eq EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
     Rule_Eq_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
   (!c cv g top e d r r'.
     Rule_Store EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
     Rule_Store_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
   (!c cv g top e d r r'.
     Rule_Prim EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
     Rule_Prim_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
   (!c cv g top e d r r'.
     Rule_DoFold EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
     Rule_DoFold_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
   (!c cv g top e d r r'.
     Rule_Clo EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
     Rule_Clo_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
   (!c cv g top e d r r'.
     Rule_App EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
     Rule_App_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
   (!c cv g top e d r r'.
     Rule_Trap EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
     Rule_Trap_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
   (* T_leaf *)
   (!c cv g top e opnd top2 l r r'.
     EmitCompOp c cv g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==>
     PO c cv g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==>
     PT c cv g top e l r r') ==>
   (* T_and *)
   (!c cv g top x y l r r1 r'.
     EmitCompT c cv g top x l r r1 ==>
     PT c cv g top x l r r1 ==>
     EmitCompT c cv g top y l r1 r' ==>
     PT c cv g top y l r1 r' ==>
     PT c cv g top (EAnd x y) l r r') ==>
   (* T_or *)
   (!c cv g top x y l nx th r r2 r'.
     EmitCompT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     PT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     lbl c nx = SOME r2 ==>
     EmitCompT c cv g top y l r2 (ILabel th :: r') ==>
     PT c cv g top y l r2 (ILabel th :: r') ==>
     lbl c th = SOME r' ==>
     PT c cv g top (EOr x y) l r r') ==>
   (* T_let *)
   (!c cv g top x a b l r r1 r'.
     EmitComp c cv g (top + 1) a (DSlot top) r r1 ==>
     PC c cv g (top + 1) a (DSlot top) r r1 ==>
     EmitCompT c cv ((x, top) :: g) (top + 1) b l r1 r' ==>
     PT c cv ((x, top) :: g) (top + 1) b l r1 r' ==>
     PT c cv g top (ELet x a b) l r r') ==>
   (* T_alias *)
   (!c cv g top x y s b l r r'.
     lookup y g = SOME s ==>
     EmitCompT c cv ((x, s) :: g) top b l r r' ==>
     PT c cv ((x, s) :: g) top b l r r' ==>
     PT c cv g top (ELet x (EVar y) b) l r r') ==>
   (* T_type *)
   (!c cv g top e l r r'.
     EmitCompT c cv g top e l r r' ==>
     PT c cv g top e l r r' ==>
     PT c cv g top (EType e) l r r') ==>
   (!c cv g top e l r r'.
     RuleT_Eq EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
     RuleT_Eq_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e l r r' ==>
     PT c cv g top e l r r') ==>
   (!c cv g top e l r r'.
     RuleT_Store EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
     RuleT_Store_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e l r r' ==>
     PT c cv g top e l r r') ==>
   (!c cv g top e l r r'.
     RuleT_Prim EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
     RuleT_Prim_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e l r r' ==>
     PT c cv g top e l r r') ==>
   (!c cv g top e l r r'.
     RuleT_DoFold EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
     RuleT_DoFold_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e l r r' ==>
     PT c cv g top e l r r') ==>
   (!c cv g top e l r r'.
     RuleT_Clo EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
     RuleT_Clo_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e l r r' ==>
     PT c cv g top e l r r') ==>
   (!c cv g top e l r r'.
     RuleT_App EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
     RuleT_App_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e l r r' ==>
     PT c cv g top e l r r') ==>
   (!c cv g top e l r r'.
     RuleT_Trap EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
     RuleT_Trap_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e l r r' ==>
     PT c cv g top e l r r') ==>
   (* O_var *)
   (!c cv g top x s r.
     lookup x g = SOME s ==>
     s < top ==>
     PO c cv g top (EVar x) (OSlot s) top r r) ==>
   (* O_lit *)
   (!c cv g top e v v' k r.
     lit_val e = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     PO c cv g top e (OConst k) top r r) ==>
   (* O_val *)
   (!c cv g top e r r'.
     EmitComp c cv g (top + 1) e (DSlot top) r r' ==>
     PC c cv g (top + 1) e (DSlot top) r r' ==>
     PO c cv g top e (OSlot top) (top + 1) r r') ==>
   (* O_type *)
   (!c cv g top e opnd top2 r r'.
     EmitCompOp c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r' ==>
     PO c cv g top (EType e) opnd top2 r r') ==>
   (!c cv g top e opnd top2 r r'.
     RuleO_Eq EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
     RuleO_Eq_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') ==>
   (!c cv g top e opnd top2 r r'.
     RuleO_Store EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
     RuleO_Store_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') ==>
   (!c cv g top e opnd top2 r r'.
     RuleO_Prim EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
     RuleO_Prim_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') ==>
   (!c cv g top e opnd top2 r r'.
     RuleO_DoFold EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
     RuleO_DoFold_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') ==>
   (!c cv g top e opnd top2 r r'.
     RuleO_Clo EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
     RuleO_Clo_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') ==>
   (!c cv g top e opnd top2 r r'.
     RuleO_App EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
     RuleO_App_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') ==>
   (!c cv g top e opnd top2 r r'.
     RuleO_Trap EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
     RuleO_Trap_All EmitComp PC EmitCompT PT EmitCompOp PO EmitCompOps PS EmitCompW PW EmitCompTA PA c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') ==>
   (* Os_nil *)
   (!c cv g top r.
     PS c cv g top [] [] r r) ==>
   (* Os_cons *)
   (!c cv g top e es opnd os top2 r r1 r'.
     EmitCompOp c cv g top e opnd top2 r r1 ==>
     PO c cv g top e opnd top2 r r1 ==>
     EmitCompOps c cv g top2 es os r1 r' ==>
     PS c cv g top2 es os r1 r' ==>
     PS c cv g top (e :: es) (opnd :: os) r r') ==>
   (* W_nil *)
   (!c cv g s r.
     PW c cv g s [] r r) ==>
   (* W_cons *)
   (!c cv g s e es r r1 r'.
     EmitComp c cv g (s + 1) e (DSlot s) r r1 ==>
     PC c cv g (s + 1) e (DSlot s) r r1 ==>
     EmitCompW c cv g (s + 1) es r1 r' ==>
     PW c cv g (s + 1) es r1 r' ==>
     PW c cv g s (e :: es) r r') ==>
   (* TA_nil *)
   (!c cv g s tt ms r'.
     PA c cv g s tt [] ms (MAP (\m. IMove (FST m) (SND m)) ms ++ r') r') ==>
   (* TA_same *)
   (!c cv g s tt x es ms r r'.
     lookup x g = SOME s ==>
     EmitCompTA c cv g (s + 1) tt es ms r r' ==>
     PA c cv g (s + 1) tt es ms r r' ==>
     PA c cv g s tt (EVar x :: es) ms r r') ==>
   (* TA_temp *)
   (!c cv g s tt e es ms r r1 r'.
     EmitComp c cv g (tt + 1) e (DSlot tt) r r1 ==>
     PC c cv g (tt + 1) e (DSlot tt) r r1 ==>
     EmitCompTA c cv g (s + 1) (tt + 1) es ((s, tt) :: ms) r1 r' ==>
     PA c cv g (s + 1) (tt + 1) es ((s, tt) :: ms) r1 r' ==>
     PA c cv g s tt (e :: es) ms r r') ==>
   (* TA_direct *)
   (!c cv g s tt e es ms r r1 r'.
     EmitComp c cv g tt e (DSlot s) r r1 ==>
     PC c cv g tt e (DSlot s) r r1 ==>
     EmitCompTA c cv (kill s g) (s + 1) tt es ms r1 r' ==>
     PA c cv (kill s g) (s + 1) tt es ms r1 r' ==>
     PA c cv g s tt (e :: es) ms r r') ==>
   ((!c cv g top e d r r'. EmitComp c cv g top e d r r' ==> PC c cv g top e d r r') /\
    (!c cv g top e l r r'. EmitCompT c cv g top e l r r' ==> PT c cv g top e l r r') /\
    (!c cv g top e opnd top2 r r'. EmitCompOp c cv g top e opnd top2 r r' ==> PO c cv g top e opnd top2 r r') /\
    (!c cv g top es os r r'. EmitCompOps c cv g top es os r r' ==> PS c cv g top es os r r') /\
    (!c cv g s es r r'. EmitCompW c cv g s es r r' ==> PW c cv g s es r r') /\
    (!c cv g s tt es ms r r'. EmitCompTA c cv g s tt es ms r r' ==> PA c cv g s tt es ms r r'))``;

val lowerIndGoals = emitPrinciples
  ["oComp_m", "oCompT_m", "oCompOp_m", "oCompOps_m", "oCompW_m", "oCompTA_m", "oComp_mut"]
  ``!c PC PT PO PS PW PA.
   (* C_lit *)
   (!g top e v v' d k r.
     lit_val e = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     PC g top e (DSlot d) (IConst d k :: r) r) ==>
   (* C_move *)
   (!g top x s d r.
     lookup x g = SOME s ==>
     s <> d ==>
     PC g top (EVar x) (DSlot d) (IMove d s :: r) r) ==>
   (* C_same *)
   (!g top x d r.
     lookup x g = SOME d ==>
     PC g top (EVar x) (DSlot d) r r) ==>
   (* C_prim *)
   (!g top f p q args ops d r r'.
     prim_of_name f = SOME p ==>
     pmap p = SOME q ==>
     LENGTH args = prim_arity p ==>
     args <> [] ==>
     CompOps c g top args ops r (IPrim d q ops :: r') ==>
     PS g top args ops r (IPrim d q ops :: r') ==>
     pguard c q ops = T ==>
     PC g top (ECall f args) (DSlot d) r r') ==>
   (* C_let *)
   (!g top x a b dst r r1 r'.
     Comp c g (top + 1) a (DSlot top) r r1 ==>
     PC g (top + 1) a (DSlot top) r r1 ==>
     Comp c ((x, top) :: g) (top + 1) b dst r1 r' ==>
     PC ((x, top) :: g) (top + 1) b dst r1 r' ==>
     PC g top (ELet x a b) dst r r') ==>
   (* C_alias *)
   (!g top x y s b dst r r'.
     lookup y g = SOME s ==>
     Comp c ((x, s) :: g) top b dst r r' ==>
     PC ((x, s) :: g) top b dst r r' ==>
     PC g top (ELet x (EVar y) b) dst r r') ==>
   (* C_if_slot *)
   (!g top tt a b d l e0 r r1 r3 r'.
     CompT c g top tt l r r1 ==>
     PT g top tt l r r1 ==>
     Comp c g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     PC g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     Comp c g top b (DSlot d) r3 (ILabel e0 :: r') ==>
     PC g top b (DSlot d) r3 (ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC g top (EIf tt a b) (DSlot d) r r') ==>
   (* C_if_ret *)
   (!g top tt a b l r r1 r3 r'.
     CompT c g top tt l r r1 ==>
     PT g top tt l r r1 ==>
     Comp c g top a DRet r1 (ILabel l :: r3) ==>
     PC g top a DRet r1 (ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     Comp c g top b DRet r3 r' ==>
     PC g top b DRet r3 r' ==>
     PC g top (EIf tt a b) DRet r r') ==>
   (* C_cond_nil *)
   (!g top d r.
     PC g top (ECond []) (DSlot d) (IPrim d PRaiseCond [] :: r) r) ==>
   (* C_cond_true *)
   (!g top x rest dst r r'.
     Comp c g top x dst r r' ==>
     PC g top x dst r r' ==>
     PC g top (ECond ((EBool T, x) :: rest)) dst r r') ==>
   (* C_cond_slot *)
   (!g top tt a rest d l e0 r r1 r3 r'.
     CompT c g top tt l r r1 ==>
     PT g top tt l r r1 ==>
     Comp c g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     PC g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     Comp c g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') ==>
     PC g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC g top (ECond ((tt, a) :: rest)) (DSlot d) r r') ==>
   (* C_cond_ret *)
   (!g top tt a rest l r r1 r3 r'.
     CompT c g top tt l r r1 ==>
     PT g top tt l r r1 ==>
     Comp c g top a DRet r1 (ILabel l :: r3) ==>
     PC g top a DRet r1 (ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     Comp c g top (ECond rest) DRet r3 r' ==>
     PC g top (ECond rest) DRet r3 r' ==>
     PC g top (ECond ((tt, a) :: rest)) DRet r r') ==>
   (* C_type *)
   (!g top e dst r r'.
     Comp c g top e dst r r' ==>
     PC g top e dst r r' ==>
     PC g top (EType e) dst r r') ==>
   (* C_and *)
   (!g top x y d l e0 kt kf r r1 r'.
     CompT c g top x l r r1 ==>
     PT g top x l r r1 ==>
     CompT c g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     PT g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     konst c kt = SOME (buriJitMachine$VBool T) ==>
     konst c kf = SOME (buriJitMachine$VBool F) ==>
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC g top (EAnd x y) (DSlot d) r r') ==>
   (* C_or *)
   (!g top x y d l nx th e0 kt kf r r2 r'.
     CompT c g top x nx r (IJump th :: ILabel nx :: r2) ==>
     PT g top x nx r (IJump th :: ILabel nx :: r2) ==>
     lbl c nx = SOME r2 ==>
     CompT c g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     PT g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     lbl c th = SOME (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     konst c kt = SOME (buriJitMachine$VBool T) ==>
     konst c kf = SOME (buriJitMachine$VBool F) ==>
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC g top (EOr x y) (DSlot d) r r') ==>
   (* C_ret *)
   (!g top e opnd top2 r r'.
     CompOp c g top e opnd top2 r (IReturn opnd :: r') ==>
     PO g top e opnd top2 r (IReturn opnd :: r') ==>
     PC g top e DRet r r') ==>
   (* C_call *)
   (!g top f args d n i r r'.
     not_prim_name f ==>
     n = (LENGTH args) ==>
     CompW c g (top + 2) args r (i :: r') ==>
     PW g (top + 2) args r (i :: r') ==>
     call_instr i d top (lower_sym f) n ==>
     PC g top (ECall f args) (DSlot d) r r') ==>
   (* C_tail *)
   (!g top f args n tt i r r'.
     not_prim_name f ==>
     n = (LENGTH args) ==>
     n + 2 <= tt ==>
     top <= tt ==>
     CompTA c g 2 tt args [] r (i :: r') ==>
     PA g 2 tt args [] r (i :: r') ==>
     tail_instr i 0 (lower_sym f) n ==>
     PC g top (ECall f args) DRet r r') ==>
   (* C_chain *)
   (!g top f a e v v' k d r r'.
     prim_of_name f = SOME buriKLSyntax$PCons ==>
     lit_val a = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     Comp c g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     PC g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     PC g top (ECall f [a; e]) (DSlot d) r r') ==>
   (* T_leaf *)
   (!g top e opnd top2 l r r'.
     CompOp c g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==>
     PO g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==>
     PT g top e l r r') ==>
   (* T_and *)
   (!g top x y l r r1 r'.
     CompT c g top x l r r1 ==>
     PT g top x l r r1 ==>
     CompT c g top y l r1 r' ==>
     PT g top y l r1 r' ==>
     PT g top (EAnd x y) l r r') ==>
   (* T_or *)
   (!g top x y l nx th r r2 r'.
     CompT c g top x nx r (IJump th :: ILabel nx :: r2) ==>
     PT g top x nx r (IJump th :: ILabel nx :: r2) ==>
     lbl c nx = SOME r2 ==>
     CompT c g top y l r2 (ILabel th :: r') ==>
     PT g top y l r2 (ILabel th :: r') ==>
     lbl c th = SOME r' ==>
     PT g top (EOr x y) l r r') ==>
   (* T_let *)
   (!g top x a b l r r1 r'.
     Comp c g (top + 1) a (DSlot top) r r1 ==>
     PC g (top + 1) a (DSlot top) r r1 ==>
     CompT c ((x, top) :: g) (top + 1) b l r1 r' ==>
     PT ((x, top) :: g) (top + 1) b l r1 r' ==>
     PT g top (ELet x a b) l r r') ==>
   (* T_alias *)
   (!g top x y s b l r r'.
     lookup y g = SOME s ==>
     CompT c ((x, s) :: g) top b l r r' ==>
     PT ((x, s) :: g) top b l r r' ==>
     PT g top (ELet x (EVar y) b) l r r') ==>
   (* T_type *)
   (!g top e l r r'.
     CompT c g top e l r r' ==>
     PT g top e l r r' ==>
     PT g top (EType e) l r r') ==>
   (* O_var *)
   (!g top x s r.
     lookup x g = SOME s ==>
     s < top ==>
     PO g top (EVar x) (OSlot s) top r r) ==>
   (* O_lit *)
   (!g top e v v' k r.
     lit_val e = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     PO g top e (OConst k) top r r) ==>
   (* O_val *)
   (!g top e r r'.
     Comp c g (top + 1) e (DSlot top) r r' ==>
     PC g (top + 1) e (DSlot top) r r' ==>
     PO g top e (OSlot top) (top + 1) r r') ==>
   (* O_type *)
   (!g top e opnd top2 r r'.
     CompOp c g top e opnd top2 r r' ==>
     PO g top e opnd top2 r r' ==>
     PO g top (EType e) opnd top2 r r') ==>
   (* Os_nil *)
   (!g top r.
     PS g top [] [] r r) ==>
   (* Os_cons *)
   (!g top e es opnd os top2 r r1 r'.
     CompOp c g top e opnd top2 r r1 ==>
     PO g top e opnd top2 r r1 ==>
     CompOps c g top2 es os r1 r' ==>
     PS g top2 es os r1 r' ==>
     PS g top (e :: es) (opnd :: os) r r') ==>
   (* W_nil *)
   (!g s r.
     PW g s [] r r) ==>
   (* W_cons *)
   (!g s e es r r1 r'.
     Comp c g (s + 1) e (DSlot s) r r1 ==>
     PC g (s + 1) e (DSlot s) r r1 ==>
     CompW c g (s + 1) es r1 r' ==>
     PW g (s + 1) es r1 r' ==>
     PW g s (e :: es) r r') ==>
   (* TA_nil *)
   (!g s tt ms r'.
     PA g s tt [] ms (MAP (\m. IMove (FST m) (SND m)) ms ++ r') r') ==>
   (* TA_same *)
   (!g s tt x es ms r r'.
     lookup x g = SOME s ==>
     CompTA c g (s + 1) tt es ms r r' ==>
     PA g (s + 1) tt es ms r r' ==>
     PA g s tt (EVar x :: es) ms r r') ==>
   (* TA_temp *)
   (!g s tt e es ms r r1 r'.
     Comp c g (tt + 1) e (DSlot tt) r r1 ==>
     PC g (tt + 1) e (DSlot tt) r r1 ==>
     CompTA c g (s + 1) (tt + 1) es ((s, tt) :: ms) r1 r' ==>
     PA g (s + 1) (tt + 1) es ((s, tt) :: ms) r1 r' ==>
     PA g s tt (e :: es) ms r r') ==>
   (* TA_direct *)
   (!g s tt e es ms r r1 r'.
     Comp c g tt e (DSlot s) r r1 ==>
     PC g tt e (DSlot s) r r1 ==>
     CompTA c (kill s g) (s + 1) tt es ms r1 r' ==>
     PA (kill s g) (s + 1) tt es ms r1 r' ==>
     PA g s tt (e :: es) ms r r') ==>
   ((!g top e d r r'. Comp c g top e d r r' ==> PC g top e d r r') /\
    (!g top e l r r'. CompT c g top e l r r' ==> PT g top e l r r') /\
    (!g top e opnd top2 r r'. CompOp c g top e opnd top2 r r' ==> PO g top e opnd top2 r r') /\
    (!g top es os r r'. CompOps c g top es os r r' ==> PS g top es os r r') /\
    (!g s es r r'. CompW c g s es r r' ==> PW g s es r r') /\
    (!g s tt es ms r r'. CompTA c g s tt es ms r r' ==> PA g s tt es ms r r') /\
    ((!g top e d r r'. Comp c g top e d r r' ==> PC g top e d r r') /\
    (!g top e l r r'. CompT c g top e l r r' ==> PT g top e l r r') /\
    (!g top e opnd top2 r r'. CompOp c g top e opnd top2 r r' ==> PO g top e opnd top2 r r') /\
    (!g top es os r r'. CompOps c g top es os r r' ==> PS g top es os r r') /\
    (!g s es r r'. CompW c g s es r r' ==> PW g s es r r') /\
    (!g s tt es ms r r'. CompTA c g s tt es ms r r' ==> PA g s tt es ms r r')))``;

val injGoals = [
  ("inj_C_Eq", ``!c cv g top e d r r'.
    Rule_Eq EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
    EmitComp c cv g top e d r r'``),
  ("inj_T_Eq", ``!c cv g top e l r r'.
    RuleT_Eq EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
    EmitCompT c cv g top e l r r'``),
  ("inj_O_Eq", ``!c cv g top e opnd top2 r r'.
    RuleO_Eq EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
    EmitCompOp c cv g top e opnd top2 r r'``),
  ("inj_C_Store", ``!c cv g top e d r r'.
    Rule_Store EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
    EmitComp c cv g top e d r r'``),
  ("inj_T_Store", ``!c cv g top e l r r'.
    RuleT_Store EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
    EmitCompT c cv g top e l r r'``),
  ("inj_O_Store", ``!c cv g top e opnd top2 r r'.
    RuleO_Store EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
    EmitCompOp c cv g top e opnd top2 r r'``),
  ("inj_C_Prim", ``!c cv g top e d r r'.
    Rule_Prim EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
    EmitComp c cv g top e d r r'``),
  ("inj_T_Prim", ``!c cv g top e l r r'.
    RuleT_Prim EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
    EmitCompT c cv g top e l r r'``),
  ("inj_O_Prim", ``!c cv g top e opnd top2 r r'.
    RuleO_Prim EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
    EmitCompOp c cv g top e opnd top2 r r'``),
  ("inj_C_DoFold", ``!c cv g top e d r r'.
    Rule_DoFold EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
    EmitComp c cv g top e d r r'``),
  ("inj_T_DoFold", ``!c cv g top e l r r'.
    RuleT_DoFold EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
    EmitCompT c cv g top e l r r'``),
  ("inj_O_DoFold", ``!c cv g top e opnd top2 r r'.
    RuleO_DoFold EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
    EmitCompOp c cv g top e opnd top2 r r'``),
  ("inj_C_Clo", ``!c cv g top e d r r'.
    Rule_Clo EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
    EmitComp c cv g top e d r r'``),
  ("inj_T_Clo", ``!c cv g top e l r r'.
    RuleT_Clo EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
    EmitCompT c cv g top e l r r'``),
  ("inj_O_Clo", ``!c cv g top e opnd top2 r r'.
    RuleO_Clo EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
    EmitCompOp c cv g top e opnd top2 r r'``),
  ("inj_C_App", ``!c cv g top e d r r'.
    Rule_App EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
    EmitComp c cv g top e d r r'``),
  ("inj_T_App", ``!c cv g top e l r r'.
    RuleT_App EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
    EmitCompT c cv g top e l r r'``),
  ("inj_O_App", ``!c cv g top e opnd top2 r r'.
    RuleO_App EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
    EmitCompOp c cv g top e opnd top2 r r'``),
  ("inj_C_Trap", ``!c cv g top e d r r'.
    Rule_Trap EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e d r r' ==>
    EmitComp c cv g top e d r r'``),
  ("inj_T_Trap", ``!c cv g top e l r r'.
    RuleT_Trap EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e l r r' ==>
    EmitCompT c cv g top e l r r'``),
  ("inj_O_Trap", ``!c cv g top e opnd top2 r r'.
    RuleO_Trap EmitComp EmitCompT EmitCompOp EmitCompOps EmitCompW EmitCompTA c cv g top e opnd top2 r r' ==>
    EmitCompOp c cv g top e opnd top2 r r'``)
];

val goals = indGoals @ lowerIndGoals @ [
 ("comp_embed", ``!c.
   (!g top e d r r'. Comp c g top e d r r' ==> !cv. EmitComp c cv g top e d r r') /\
   (!g top e l r r'. CompT c g top e l r r' ==> !cv. EmitCompT c cv g top e l r r') /\
   (!g top e opnd top2 r r'. CompOp c g top e opnd top2 r r' ==> !cv. EmitCompOp c cv g top e opnd top2 r r') /\
   (!g top es os r r'. CompOps c g top es os r r' ==> !cv. EmitCompOps c cv g top es os r r') /\
   (!g s es r r'. CompW c g s es r r' ==> !cv. EmitCompW c cv g s es r r') /\
   (!g s tt es ms r r'. CompTA c g s tt es ms r r' ==> !cv. EmitCompTA c cv g s tt es ms r r')``),
 ("comp_embed_fn", ``!c ps b. CompFn c ps b ==>
   ?r'. EmitComp c [] (bind ps 2) (2 + LENGTH ps) b DRet (code_ins c) r'``)
] @ injGoals;
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitEmitRel.JitEmitRel." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEmitRel.JitEmitRel." goals;
val _ = export_theory();
