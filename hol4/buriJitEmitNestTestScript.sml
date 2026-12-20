open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriJitBytecodeTheory buriJitMachineTheory
     buriJitFloatTheory buriJitDisplayTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLPrimitivesTheory buriJitLowerRelTheory;
val _ = new_theory "buriJitEmitNestTest";

(* rocq/JitEmitNestTest.v. RD_seq includes a second code object. *)
Type nestRelC = “:code -> num list list -> env -> num ->
  expr -> dest -> instr list -> instr list -> bool”
Type nestRelT = “:code -> num list list -> env -> num ->
  expr -> num -> instr list -> instr list -> bool”
Type nestRelO = “:code -> num list list -> env -> num ->
  expr -> operand -> num -> instr list -> instr list -> bool”
Type nestRelS = “:code -> num list list -> env -> num ->
  expr list -> operand list -> instr list -> instr list -> bool”
Type nestRelW = “:code -> num list list -> env -> num ->
  expr list -> instr list -> instr list -> bool”
Type nestRelA = “:code -> num list list -> env -> num ->
  num -> expr list -> (num # num) list -> instr list -> instr list -> bool”

Definition Rule_Dummy_def:
 Rule_Dummy (Cp:nestRelC) (Ct:nestRelT) (Co:nestRelO)
   (Cs:nestRelS) (Cw:nestRelW) (Ca:nestRelA)
   (c:code) (cv:num list list) (g:env) (top:num) (e:expr) (d:dest)
   (r:instr list) (r':instr list) <=>
   ?c2 cv2 g2 top2 t a b e2 slot l r1 r2 q q'.
     e = EApp t [a;b] /\ d = DSlot slot /\
     Cp c2 cv2 g2 top2 e2 DRet q q' /\ Ct c cv g top t l r r1 /\
     Cp c cv g top a (DSlot slot) r1 r2 /\ Cp c cv g top b (DSlot slot) r2 r'
End

Definition Rule_Dummy_All_def:
 Rule_Dummy_All PC QC PT QT PO QO PS QS PW QW PA QA =
   Rule_Dummy
   (\c cv g top e d r r'. PC c cv g top e d r r' /\ QC c cv g top e d r r')
   (\c cv g top e l r r'. PT c cv g top e l r r' /\ QT c cv g top e l r r')
   (\c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' /\ QO c cv g top e opnd top2 r r')
   (\c cv g top es os r r'. PS c cv g top es os r r' /\ QS c cv g top es os r r')
   (\c cv g top es r r'. PW c cv g top es r r' /\ QW c cv g top es r r')
   (\c cv g top t es ms r r'. PA c cv g top t es ms r r' /\ QA c cv g top t es ms r r')
End

Inductive NestComp:
 (* C_lit *)
 (!c (cv:num list list) g top e v v' d k r.
     lit_val e = SOME v /\ konst c k = SOME v' /\ VR v v' ==>
     NestComp c cv g top e (DSlot d) (IConst d k :: r) r) /\
 (* C_move *)
 (!c (cv:num list list) g top x s d r.
     lookup x g = SOME s /\ s <> d ==>
     NestComp c cv g top (EVar x) (DSlot d) (IMove d s :: r) r) /\
 (* C_same *)
 (!c (cv:num list list) g top x d r.
     lookup x g = SOME d ==> NestComp c cv g top (EVar x) (DSlot d) r r) /\
 (* C_prim *)
 (!c (cv:num list list) g top f p q args ops d r r'.
     prim_of_name f = SOME p /\ pmap p = SOME q /\ LENGTH args = prim_arity p /\ args <> [] /\
     NestCompOps c cv g top args ops r (IPrim d q ops :: r') /\ pguard c q ops = T ==>
     NestComp c cv g top (ECall f args) (DSlot d) r r') /\
 (* C_let *)
 (!c (cv:num list list) g top x a b dst r r1 r'.
     NestComp c cv g (top + 1) a (DSlot top) r r1 /\
     NestComp c cv ((x, top) :: g) (top + 1) b dst r1 r' ==> NestComp c cv g top (ELet x a b) dst r r') /\
 (* C_alias *)
 (!c (cv:num list list) g top x y s b dst r r'.
     lookup y g = SOME s /\
     NestComp c cv ((x, s) :: g) top b dst r r' ==> NestComp c cv g top (ELet x (EVar y) b) dst r r') /\
 (* C_if_slot *)
 (!c (cv:num list list) g top tt a b d l e0 r r1 r3 r'.
     NestCompT c cv g top tt l r r1 /\
     NestComp c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) /\ lbl c l = SOME r3 /\
     NestComp c cv g top b (DSlot d) r3 (ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     NestComp c cv g top (EIf tt a b) (DSlot d) r r') /\
 (* C_if_ret *)
 (!c (cv:num list list) g top tt a b l r r1 r3 r'.
     NestCompT c cv g top tt l r r1 /\
     NestComp c cv g top a DRet r1 (ILabel l :: r3) /\ lbl c l = SOME r3 /\ NestComp c cv g top b DRet r3 r' ==>
     NestComp c cv g top (EIf tt a b) DRet r r') /\
 (* C_cond_nil *)
 (!c (cv:num list list) g top d r.
     NestComp c cv g top (ECond []) (DSlot d) (IPrim d PRaiseCond [] :: r) r) /\
 (* C_cond_true *)
 (!c (cv:num list list) g top x rest dst r r'.
     NestComp c cv g top x dst r r' ==>
     NestComp c cv g top (ECond ((EBool T, x) :: rest)) dst r r') /\
 (* C_cond_slot *)
 (!c (cv:num list list) g top tt a rest d l e0 r r1 r3 r'.
     NestCompT c cv g top tt l r r1 /\
     NestComp c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) /\ lbl c l = SOME r3 /\
     NestComp c cv g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     NestComp c cv g top (ECond ((tt, a) :: rest)) (DSlot d) r r') /\
 (* C_cond_ret *)
 (!c (cv:num list list) g top tt a rest l r r1 r3 r'.
     NestCompT c cv g top tt l r r1 /\
     NestComp c cv g top a DRet r1 (ILabel l :: r3) /\ lbl c l = SOME r3 /\ NestComp c cv g top (ECond rest) DRet r3 r' ==>
     NestComp c cv g top (ECond ((tt, a) :: rest)) DRet r r') /\
 (* C_type *)
 (!c (cv:num list list) g top e dst r r'.
     NestComp c cv g top e dst r r' ==> NestComp c cv g top (EType e) dst r r') /\
 (* C_and *)
 (!c (cv:num list list) g top x y d l e0 kt kf r r1 r'.
     NestCompT c cv g top x l r r1 /\
     NestCompT c cv g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     NestComp c cv g top (EAnd x y) (DSlot d) r r') /\
 (* C_or *)
 (!c (cv:num list list) g top x y d l nx th e0 kt kf r r2 r'.
     NestCompT c cv g top x nx r (IJump th :: ILabel nx :: r2) /\
     lbl c nx = SOME r2 /\
     NestCompT c cv g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     lbl c th = SOME (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') /\
     konst c kt = SOME (buriJitMachine$VBool T) /\ konst c kf = SOME (buriJitMachine$VBool F) /\
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') /\ lbl c e0 = SOME r' ==>
     NestComp c cv g top (EOr x y) (DSlot d) r r') /\
 (* C_ret *)
 (!c (cv:num list list) g top e opnd top2 r r'.
     NestCompOp c cv g top e opnd top2 r (IReturn opnd :: r') ==> NestComp c cv g top e DRet r r') /\
 (* C_call *)
 (!c (cv:num list list) g top f args d n i r r'.
     not_prim_name f /\ n = (LENGTH args) /\
     NestCompW c cv g (top + 2) args r (i :: r') /\ call_instr i d top (lower_sym f) n ==>
     NestComp c cv g top (ECall f args) (DSlot d) r r') /\
 (* C_tail *)
 (!c (cv:num list list) g top f args n tt i r r'.
     not_prim_name f /\ n = (LENGTH args) /\
     n + 2 <= tt /\ top <= tt /\ NestCompTA c cv g 2 tt args [] r (i :: r') /\
     tail_instr i 0 (lower_sym f) n ==>
     NestComp c cv g top (ECall f args) DRet r r') /\
 (* C_chain *)
 (!c (cv:num list list) g top f a e v v' k d r r'.
     prim_of_name f = SOME buriKLSyntax$PCons /\
     lit_val a = SOME v /\ konst c k = SOME v' /\ VR v v' /\
     NestComp c cv g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     NestComp c cv g top (ECall f [a; e]) (DSlot d) r r') /\
 (* C_Dummy with RD_seq inlined for strict positivity. *)
 (!c cv c2 cv2 g g2 top top2 t a b e2 d l r r1 r2 r' q q'.
   NestComp c2 cv2 g2 top2 e2 DRet q q' /\ NestCompT c cv g top t l r r1 /\
   NestComp c cv g top a (DSlot d) r1 r2 /\ NestComp c cv g top b (DSlot d) r2 r' ==>
   NestComp c cv g top (EApp t [a;b]) (DSlot d) r r') /\
 (* T_leaf *)
 (!c (cv:num list list) g top e opnd top2 l r r'.
     NestCompOp c cv g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==> NestCompT c cv g top e l r r') /\
 (* T_and *)
 (!c (cv:num list list) g top x y l r r1 r'.
     NestCompT c cv g top x l r r1 /\ NestCompT c cv g top y l r1 r' ==> NestCompT c cv g top (EAnd x y) l r r') /\
 (* T_or *)
 (!c (cv:num list list) g top x y l nx th r r2 r'.
     NestCompT c cv g top x nx r (IJump th :: ILabel nx :: r2) /\
     lbl c nx = SOME r2 /\ NestCompT c cv g top y l r2 (ILabel th :: r') /\ lbl c th = SOME r' ==>
     NestCompT c cv g top (EOr x y) l r r') /\
 (* T_let *)
 (!c (cv:num list list) g top x a b l r r1 r'.
     NestComp c cv g (top + 1) a (DSlot top) r r1 /\
     NestCompT c cv ((x, top) :: g) (top + 1) b l r1 r' ==> NestCompT c cv g top (ELet x a b) l r r') /\
 (* T_alias *)
 (!c (cv:num list list) g top x y s b l r r'.
     lookup y g = SOME s /\
     NestCompT c cv ((x, s) :: g) top b l r r' ==> NestCompT c cv g top (ELet x (EVar y) b) l r r') /\
 (* T_type *)
 (!c (cv:num list list) g top e l r r'.
     NestCompT c cv g top e l r r' ==> NestCompT c cv g top (EType e) l r r') /\
 (* O_var *)
 (!c (cv:num list list) g top x s r.
     lookup x g = SOME s /\ s < top ==> NestCompOp c cv g top (EVar x) (OSlot s) top r r) /\
 (* O_lit *)
 (!c (cv:num list list) g top e v v' k r.
     lit_val e = SOME v /\ konst c k = SOME v' /\ VR v v' ==>
     NestCompOp c cv g top e (OConst k) top r r) /\
 (* O_val *)
 (!c (cv:num list list) g top e r r'.
     NestComp c cv g (top + 1) e (DSlot top) r r' ==>
     NestCompOp c cv g top e (OSlot top) (top + 1) r r') /\
 (* O_type *)
 (!c (cv:num list list) g top e opnd top2 r r'.
     NestCompOp c cv g top e opnd top2 r r' ==> NestCompOp c cv g top (EType e) opnd top2 r r') /\
 (* Os_nil *)
 (!c (cv:num list list) g top r.
     NestCompOps c cv g top [] [] r r) /\
 (* Os_cons *)
 (!c (cv:num list list) g top e es opnd os top2 r r1 r'.
     NestCompOp c cv g top e opnd top2 r r1 /\
     NestCompOps c cv g top2 es os r1 r' ==> NestCompOps c cv g top (e :: es) (opnd :: os) r r') /\
 (* W_nil *)
 (!c (cv:num list list) g s r.
     NestCompW c cv g s [] r r) /\
 (* W_cons *)
 (!c (cv:num list list) g s e es r r1 r'.
     NestComp c cv g (s + 1) e (DSlot s) r r1 /\ NestCompW c cv g (s + 1) es r1 r' ==>
     NestCompW c cv g s (e :: es) r r') /\
 (* TA_nil *)
 (!c (cv:num list list) g s tt ms r'.
     NestCompTA c cv g s tt [] ms (MAP (\m. IMove (FST m) (SND m)) ms ++ r') r') /\
 (* TA_same *)
 (!c (cv:num list list) g s tt x es ms r r'.
     lookup x g = SOME s /\ NestCompTA c cv g (s + 1) tt es ms r r' ==>
     NestCompTA c cv g s tt (EVar x :: es) ms r r') /\
 (* TA_temp *)
 (!c (cv:num list list) g s tt e es ms r r1 r'.
     NestComp c cv g (tt + 1) e (DSlot tt) r r1 /\
     NestCompTA c cv g (s + 1) (tt + 1) es ((s, tt) :: ms) r1 r' ==> NestCompTA c cv g s tt (e :: es) ms r r') /\
 (* TA_direct *)
 (!c (cv:num list list) g s tt e es ms r r1 r'.
     NestComp c cv g tt e (DSlot s) r r1 /\
     NestCompTA c cv (kill s g) (s + 1) tt es ms r1 r' ==> NestCompTA c cv g s tt (e :: es) ms r r')
End

Definition Suf_def:
 Suf (r':instr list) r <=> ?p. r = p ++ r'
End

(* NestShape. Tree is a rejected Fail declaration in Rocq. *)
Definition ShapeRuleD_def:
 ShapeRuleD (c:num) (nest:num -> num list -> bool) cp ct g (n:num) <=>
   ?a b. n = a + b /\ cp g a /\ ct g T /\ cp (a::g) b /\ nest c g
End

Inductive ShapeCp:
 (!c nest g. ShapeCp (c:num) (nest:num -> num list -> bool) g 0) /\
 (!c nest g a b. ShapeCp c nest g a /\ ShapeCt c nest g T /\
   ShapeCp c nest (a::g) b /\ nest c g ==> ShapeCp c nest g (a+b)) /\
 (!c nest g n. ShapeCp c nest g n ==> ShapeCt c nest g T)
End

(* NestIdx *)
Definition IdxRuleD_def:
 IdxRuleD (cp:num -> num list -> num -> bool) (ct:num -> num list -> bool -> bool) c g m <=>
   ?c' n. m = SUC n /\ cp c' [] n /\ ct c g T
End

Inductive IdxCp:
 (!c g. IdxCp (c:num) (g:num list) 0) /\
 (!c c' g n. IdxCp c' [] n /\ IdxCt c g T ==> IdxCp c g (SUC n)) /\
 (!c g n. IdxCp c g n ==> IdxCt c g T)
End

(* Split the six conclusions under the same section variables and hypotheses. *)
val (motives,body) = strip_forall
 “!PC PT PO PS PW PA.
  (* C_lit *)
  (!c cv g top e v v' d k r. lit_val e = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     PC c cv g top e (DSlot d) (IConst d k :: r) r) ==>
  (* C_move *)
  (!c cv g top x s d r. lookup x g = SOME s ==>
     s <> d ==>
     PC c cv g top (EVar x) (DSlot d) (IMove d s :: r) r) ==>
  (* C_same *)
  (!c cv g top x d r. lookup x g = SOME d ==>
     PC c cv g top (EVar x) (DSlot d) r r) ==>
  (* C_prim *)
  (!c cv g top f p q args ops d r r'. prim_of_name f = SOME p ==>
     pmap p = SOME q ==>
     LENGTH args = prim_arity p ==>
     args <> [] ==>
     NestCompOps c cv g top args ops r (IPrim d q ops :: r') ==>
     PS c cv g top args ops r (IPrim d q ops :: r') ==>
     pguard c q ops = T ==>
     PC c cv g top (ECall f args) (DSlot d) r r') ==>
  (* C_let *)
  (!c cv g top x a b dst r r1 r'. NestComp c cv g (top + 1) a (DSlot top) r r1 ==>
     PC c cv g (top + 1) a (DSlot top) r r1 ==>
     NestComp c cv ((x, top) :: g) (top + 1) b dst r1 r' ==>
     PC c cv ((x, top) :: g) (top + 1) b dst r1 r' ==>
     PC c cv g top (ELet x a b) dst r r') ==>
  (* C_alias *)
  (!c cv g top x y s b dst r r'. lookup y g = SOME s ==>
     NestComp c cv ((x, s) :: g) top b dst r r' ==>
     PC c cv ((x, s) :: g) top b dst r r' ==>
     PC c cv g top (ELet x (EVar y) b) dst r r') ==>
  (* C_if_slot *)
  (!c cv g top t a b d l e0 r r1 r3 r'. NestCompT c cv g top t l r r1 ==>
     PT c cv g top t l r r1 ==>
     NestComp c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     PC c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     NestComp c cv g top b (DSlot d) r3 (ILabel e0 :: r') ==>
     PC c cv g top b (DSlot d) r3 (ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (EIf t a b) (DSlot d) r r') ==>
  (* C_if_ret *)
  (!c cv g top t a b l r r1 r3 r'. NestCompT c cv g top t l r r1 ==>
     PT c cv g top t l r r1 ==>
     NestComp c cv g top a DRet r1 (ILabel l :: r3) ==>
     PC c cv g top a DRet r1 (ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     NestComp c cv g top b DRet r3 r' ==>
     PC c cv g top b DRet r3 r' ==>
     PC c cv g top (EIf t a b) DRet r r') ==>
  (* C_cond_nil *)
  (!c cv g top d r. PC c cv g top (ECond []) (DSlot d) (IPrim d PRaiseCond [] :: r) r) ==>
  (* C_cond_true *)
  (!c cv g top x rest dst r r'. NestComp c cv g top x dst r r' ==>
     PC c cv g top x dst r r' ==>
     PC c cv g top (ECond ((EBool T, x) :: rest)) dst r r') ==>
  (* C_cond_slot *)
  (!c cv g top t a rest d l e0 r r1 r3 r'. NestCompT c cv g top t l r r1 ==>
     PT c cv g top t l r r1 ==>
     NestComp c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     PC c cv g top a (DSlot d) r1 (IJump e0 :: ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     NestComp c cv g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') ==>
     PC c cv g top (ECond rest) (DSlot d) r3 (ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (ECond ((t, a) :: rest)) (DSlot d) r r') ==>
  (* C_cond_ret *)
  (!c cv g top t a rest l r r1 r3 r'. NestCompT c cv g top t l r r1 ==>
     PT c cv g top t l r r1 ==>
     NestComp c cv g top a DRet r1 (ILabel l :: r3) ==>
     PC c cv g top a DRet r1 (ILabel l :: r3) ==>
     lbl c l = SOME r3 ==>
     NestComp c cv g top (ECond rest) DRet r3 r' ==>
     PC c cv g top (ECond rest) DRet r3 r' ==>
     PC c cv g top (ECond ((t, a) :: rest)) DRet r r') ==>
  (* C_type *)
  (!c cv g top e dst r r'. NestComp c cv g top e dst r r' ==>
     PC c cv g top e dst r r' ==>
     PC c cv g top (EType e) dst r r') ==>
  (* C_and *)
  (!c cv g top x y d l e0 kt kf r r1 r'. NestCompT c cv g top x l r r1 ==>
     PT c cv g top x l r r1 ==>
     NestCompT c cv g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     PT c cv g top y l r1 (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     konst c kt = SOME (buriJitMachine$VBool T) ==>
     konst c kf = SOME (buriJitMachine$VBool F) ==>
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (EAnd x y) (DSlot d) r r') ==>
  (* C_or *)
  (!c cv g top x y d l nx th e0 kt kf r r2 r'. NestCompT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     PT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     lbl c nx = SOME r2 ==>
     NestCompT c cv g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     PT c cv g top y l r2 (ILabel th :: IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     lbl c th = SOME (IConst d kt :: IJump e0 :: ILabel l :: IConst d kf :: ILabel e0 :: r') ==>
     konst c kt = SOME (buriJitMachine$VBool T) ==>
     konst c kf = SOME (buriJitMachine$VBool F) ==>
     lbl c l = SOME (IConst d kf :: ILabel e0 :: r') ==>
     lbl c e0 = SOME r' ==>
     PC c cv g top (EOr x y) (DSlot d) r r') ==>
  (* C_ret *)
  (!c cv g top e opnd top2 r r'. NestCompOp c cv g top e opnd top2 r (IReturn opnd :: r') ==>
     PO c cv g top e opnd top2 r (IReturn opnd :: r') ==>
     PC c cv g top e DRet r r') ==>
  (* C_call *)
  (!c cv g top f args d n i r r'. not_prim_name f ==>
     n = (LENGTH args) ==>
     NestCompW c cv g (top + 2) args r (i :: r') ==>
     PW c cv g (top + 2) args r (i :: r') ==>
     call_instr i d top (lower_sym f) n ==>
     PC c cv g top (ECall f args) (DSlot d) r r') ==>
  (* C_tail *)
  (!c cv g top f args n t i r r'. not_prim_name f ==>
     n = (LENGTH args) ==>
     n + 2 <= t ==>
     top <= t ==>
     NestCompTA c cv g 2 t args [] r (i :: r') ==>
     PA c cv g 2 t args [] r (i :: r') ==>
     tail_instr i 0 (lower_sym f) n ==>
     PC c cv g top (ECall f args) DRet r r') ==>
  (* C_chain *)
  (!c cv g top f a e v v' k d r r'. prim_of_name f = SOME buriKLSyntax$PCons ==>
     lit_val a = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     NestComp c cv g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     PC c cv g top e (DSlot d) r (IPrim d buriJitMachine$PCons [OConst k; OSlot d] :: r') ==>
     PC c cv g top (ECall f [a; e]) (DSlot d) r r') ==>
  (* C_Dummy *)
  (!c cv g top e d r r'. Rule_Dummy NestComp NestCompT NestCompOp NestCompOps NestCompW NestCompTA c cv g top e d r r' ==>
     Rule_Dummy_All NestComp PC NestCompT PT NestCompOp PO NestCompOps PS NestCompW PW NestCompTA PA c cv g top e d r r' ==>
     PC c cv g top e d r r') ==>
  (* T_leaf *)
  (!c cv g top e opnd top2 l r r'. NestCompOp c cv g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==>
     PO c cv g top e opnd top2 r (IJumpIfFalse opnd l :: r') ==>
     PT c cv g top e l r r') ==>
  (* T_and *)
  (!c cv g top x y l r r1 r'. NestCompT c cv g top x l r r1 ==>
     PT c cv g top x l r r1 ==>
     NestCompT c cv g top y l r1 r' ==>
     PT c cv g top y l r1 r' ==>
     PT c cv g top (EAnd x y) l r r') ==>
  (* T_or *)
  (!c cv g top x y l nx th r r2 r'. NestCompT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     PT c cv g top x nx r (IJump th :: ILabel nx :: r2) ==>
     lbl c nx = SOME r2 ==>
     NestCompT c cv g top y l r2 (ILabel th :: r') ==>
     PT c cv g top y l r2 (ILabel th :: r') ==>
     lbl c th = SOME r' ==>
     PT c cv g top (EOr x y) l r r') ==>
  (* T_let *)
  (!c cv g top x a b l r r1 r'. NestComp c cv g (top + 1) a (DSlot top) r r1 ==>
     PC c cv g (top + 1) a (DSlot top) r r1 ==>
     NestCompT c cv ((x, top) :: g) (top + 1) b l r1 r' ==>
     PT c cv ((x, top) :: g) (top + 1) b l r1 r' ==>
     PT c cv g top (ELet x a b) l r r') ==>
  (* T_alias *)
  (!c cv g top x y s b l r r'. lookup y g = SOME s ==>
     NestCompT c cv ((x, s) :: g) top b l r r' ==>
     PT c cv ((x, s) :: g) top b l r r' ==>
     PT c cv g top (ELet x (EVar y) b) l r r') ==>
  (* T_type *)
  (!c cv g top e l r r'. NestCompT c cv g top e l r r' ==>
     PT c cv g top e l r r' ==>
     PT c cv g top (EType e) l r r') ==>
  (* O_var *)
  (!c cv g top x s r. lookup x g = SOME s ==>
     s < top ==>
     PO c cv g top (EVar x) (OSlot s) top r r) ==>
  (* O_lit *)
  (!c cv g top e v v' k r. lit_val e = SOME v ==>
     konst c k = SOME v' ==>
     VR v v' ==>
     PO c cv g top e (OConst k) top r r) ==>
  (* O_val *)
  (!c cv g top e r r'. NestComp c cv g (top + 1) e (DSlot top) r r' ==>
     PC c cv g (top + 1) e (DSlot top) r r' ==>
     PO c cv g top e (OSlot top) (top + 1) r r') ==>
  (* O_type *)
  (!c cv g top e opnd top2 r r'. NestCompOp c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r' ==>
     PO c cv g top (EType e) opnd top2 r r') ==>
  (* Os_nil *)
  (!c cv g top r. PS c cv g top [] [] r r) ==>
  (* Os_cons *)
  (!c cv g top e es opnd os top2 r r1 r'. NestCompOp c cv g top e opnd top2 r r1 ==>
     PO c cv g top e opnd top2 r r1 ==>
     NestCompOps c cv g top2 es os r1 r' ==>
     PS c cv g top2 es os r1 r' ==>
     PS c cv g top (e :: es) (opnd :: os) r r') ==>
  (* W_nil *)
  (!c cv g s r. PW c cv g s [] r r) ==>
  (* W_cons *)
  (!c cv g s e es r r1 r'. NestComp c cv g (s + 1) e (DSlot s) r r1 ==>
     PC c cv g (s + 1) e (DSlot s) r r1 ==>
     NestCompW c cv g (s + 1) es r1 r' ==>
     PW c cv g (s + 1) es r1 r' ==>
     PW c cv g s (e :: es) r r') ==>
  (* TA_nil *)
  (!c cv g s t ms r'. PA c cv g s t [] ms (MAP (\m. IMove (FST m) (SND m)) ms ++ r') r') ==>
  (* TA_same *)
  (!c cv g s t x es ms r r'. lookup x g = SOME s ==>
     NestCompTA c cv g (s + 1) t es ms r r' ==>
     PA c cv g (s + 1) t es ms r r' ==>
     PA c cv g s t (EVar x :: es) ms r r') ==>
  (* TA_temp *)
  (!c cv g s t e es ms r r1 r'. NestComp c cv g (t + 1) e (DSlot t) r r1 ==>
     PC c cv g (t + 1) e (DSlot t) r r1 ==>
     NestCompTA c cv g (s + 1) (t + 1) es ((s, t) :: ms) r1 r' ==>
     PA c cv g (s + 1) (t + 1) es ((s, t) :: ms) r1 r' ==>
     PA c cv g s t (e :: es) ms r r') ==>
  (* TA_direct *)
  (!c cv g s t e es ms r r1 r'. NestComp c cv g t e (DSlot s) r r1 ==>
     PC c cv g t e (DSlot s) r r1 ==>
     NestCompTA c cv (kill s g) (s + 1) t es ms r1 r' ==>
     PA c cv (kill s g) (s + 1) t es ms r1 r' ==>
     PA c cv g s t (e :: es) ms r r') ==>
  (!c cv g top e d r r'. NestComp c cv g top e d r r' ==>
     PC c cv g top e d r r') /\
  (!c cv g top e l r r'. NestCompT c cv g top e l r r' ==>
     PT c cv g top e l r r') /\
  (!c cv g top e opnd top2 r r'. NestCompOp c cv g top e opnd top2 r r' ==>
     PO c cv g top e opnd top2 r r') /\
  (!c cv g top es os r r'. NestCompOps c cv g top es os r r' ==>
     PS c cv g top es os r r') /\
  (!c cv g s es r r'. NestCompW c cv g s es r r' ==>
     PW c cv g s es r r') /\
  (!c cv g s t es ms r r'. NestCompTA c cv g s t es ms r r' ==>
     PA c cv g s t es ms r r')”;
val (cases,conclusions) = strip_imp body;
val inductionGoals = ListPair.zipEq
 (["JitEmitRelDummy.Comp_ind'",
   "JitEmitRelDummy.CompT_ind'",
   "JitEmitRelDummy.CompOp_ind'",
   "JitEmitRelDummy.CompOps_ind'",
   "JitEmitRelDummy.CompW_ind'",
   "JitEmitRelDummy.CompTA_ind'"],
  map (fn conclusion => list_mk_forall (motives,list_mk_imp (cases,conclusion)))
      (strip_conj conclusions));

val goals = [
 ("Rule_Dummy_map", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_Dummy PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_Dummy QC QT QO QS QW QA c cv g top e d r r'``),
 ("Rule_Dummy_all", ``!PC QC PT QT PO QO PS QS PW QW PA QA.
   (!c cv g top e d r r'. PC c cv g top e d r r' ==> QC c cv g top e d r r') ==>
   (!c cv g top e l r r'. PT c cv g top e l r r' ==> QT c cv g top e l r r') ==>
   (!c cv g top e opnd top2 r r'. PO c cv g top e opnd top2 r r' ==> QO c cv g top e opnd top2 r r') ==>
   (!c cv g top es os r r'. PS c cv g top es os r r' ==> QS c cv g top es os r r') ==>
   (!c cv g top es r r'. PW c cv g top es r r' ==> QW c cv g top es r r') ==>
   (!c cv g top t es ms r r'. PA c cv g top t es ms r r' ==> QA c cv g top t es ms r r') ==>
   !c cv g top e d r r'.
   Rule_Dummy PC PT PO PS PW PA c cv g top e d r r' ==>
   Rule_Dummy_All PC QC PT QT PO QO PS QS PW QW PA QA c cv g top e d r r'``)
] @ inductionGoals @ [
 ("JitEmitRelDummy.suf_refl", “!r. Suf r r”),
 ("JitEmitRelDummy.suf_cons", “!r' i r. Suf r' r ==>
     Suf r' (i :: r)”),
 ("JitEmitRelDummy.suf_app", “!r' p r. Suf r' r ==>
     Suf r' (p ++ r)”),
 ("JitEmitRelDummy.suffix", “
 (!c cv g top e d r r'. NestComp c cv g top e d r r' ==>
     Suf r' r) /\
 (!c cv g top e l r r'. NestCompT c cv g top e l r r' ==>
     Suf r' r) /\
 (!c cv g top e opnd top2 r r'. NestCompOp c cv g top e opnd top2 r r' ==>
     Suf r' r) /\
 (!c cv g top es os r r'. NestCompOps c cv g top es os r r' ==>
     Suf r' r) /\
 (!c cv g s es r r'. NestCompW c cv g s es r r' ==>
     Suf r' r) /\
 (!c cv g s t es ms r r'. NestCompTA c cv g s t es ms r r' ==>
     Suf r' r)”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitEmitNestTest.JitEmitNestTest." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitEmitNestTest.JitEmitNestTest." goals;
val _ = export_theory();
