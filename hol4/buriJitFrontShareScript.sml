open HolKernel Parse boolLib bossLib arithmeticTheory listTheory
     pairTheory optionTheory stringTheory buriObservationTheory
     buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLParseTheory buriKLPortTheory
     buriJitProfileTheory buriJitLowerRelTheory buriJitLowerStepTheory
     buriJitLowerStage0Theory buriJitKRefTheory buriJitKRefBaseTheory
     buriJitFrontCheckTheory;
val _ = new_theory "buriJitFrontShare";
val _ = numLib.prefer_num();

Definition thaw_name_def:
 thaw_name = buriKLSyntax$of_string "thaw"
End

Definition thaw_e_def:
 thaw_e label = ECall thaw_name [EVar label]
End

Definition is_thaw_of_def:
 (is_thaw_of label (ECall t [EVar h]) =
    (text_eqb t thaw_name /\ text_eqb h label)) /\
 (is_thaw_of label _ = F)
End

Definition hd_name_def:
 hd_name = buriKLSyntax$of_string "hd"
End

Definition tl_name_def:
 tl_name = buriKLSyntax$of_string "tl"
End

Definition D_hp_def:
 D_hp = [(hd_name,FPrim PHd); (tl_name,FPrim PTl)]
End

Type path = “:num list # bool list”

Definition pop_def:
 (pop flag (buriKLValue$VCons a d) = SOME (if flag then a else d)) /\
 (pop flag _ = NONE)
End

Definition pops_def:
 (pops v [] = SOME v) /\
 (pops v (flag::ops) =
   case pop flag v of SOME w => pops w ops | NONE => NONE)
End

Definition op_of_def:
 op_of f = if text_eqb f hd_name then SOME T else
           if text_eqb f tl_name then SOME F else NONE
End

Definition path_of_def:
 (path_of (EVar x) = SOME (x,[])) /\
 (path_of (ECall f [a]) =
   case (op_of f,path_of a) of
     (SOME flag,SOME (x,ops)) => SOME (x,ops ++ [flag])
   | _ => NONE) /\
 (path_of _ = NONE)
Termination
 WF_REL_TAC `measure expr_size` >> simp [expr_size_def]
End

Type facts = “:(num list # path) list”

Definition flookup_def:
 (flookup y ([]:facts) = NONE) /\
 (flookup y ((z,p)::ps) = if text_eqb y z then SOME p else flookup y ps)
End

Definition fdrop_def:
 fdrop x (ps:facts) =
   FILTER (\q. ~text_eqb (FST q) x /\ ~text_eqb (FST (SND q)) x) ps
End

Definition canon_def:
 canon ps e = case path_of e of
   SOME (x,ops) => (case flookup x ps of
      SOME (b,ops0) => SOME (b,ops0 ++ ops)
    | NONE => SOME (x,ops))
 | NONE => NONE
End

Definition path_eqb_def:
 path_eqb (p:path) (q:path) =
   (text_eqb (FST p) (FST q) /\ forall2b (\a b. a = b) (SND p) (SND q))
End

Definition reuse_path_def:
 reuse_path g ps pt src dst = case dst of
   EVar y => (case (flookup y pt,canon ps src) of
     (SOME p,SOME q) => if path_eqb p q /\ buriKLParse$bound g (FST p)
                        then SOME p else NONE
   | _ => NONE)
 | _ => NONE
End

Definition reuse_var_def:
 reuse_var g ps pt src dst = IS_SOME (reuse_path g ps pt src dst)
End

Definition then_chk_def:
 (then_chk check g ps pt src dst =
   (check g src dst \/ reuse_var g ps pt src dst \/
    case (src,dst) of
      (ECall f xs,ECall h ys) => text_eqb f h /\ then_chk_es check g ps pt xs ys
    | (ELet x a b,ELet y c d) => text_eqb x y /\
        ((case reuse_path g ps pt a c of
            SOME p => ~text_eqb (FST p) x /\
              then_chk check (x::g) ((x,p)::fdrop x ps) ((x,p)::fdrop x pt) b d
          | NONE => F) \/
         (then_chk check g ps pt a c /\ then_chk check (x::g) (fdrop x ps) (fdrop x pt) b d))
    | _ => F)) /\
 (then_chk_es check g ps pt [] [] = T) /\
 (then_chk_es check g ps pt (a::xs) (b::ys) =
   (then_chk check g ps pt a b /\ then_chk_es check g ps pt xs ys)) /\
 (then_chk_es check g ps pt _ _ = F)
Termination
 WF_REL_TAC `measure (\z. case z of INL (_,_,_,_,e,_) => expr_size e
   | INR (_,_,_,_,es,_) => expr3_size es)` >> simp [expr_size_def]
End

Definition chain_fact_def:
 chain_fact g g0 pt x src dst =
   case src of
     ECall f [EVar y] =>
       (case op_of f of
          SOME flag => if expr_eqb src dst /\ buriKLParse$bound g y then
            (case flookup y pt of
               SOME (b,ops) => (x,(b,ops ++ [flag]))::fdrop x pt
             | NONE => if buriKLParse$bound g0 y then (x,(y,[flag]))::fdrop x pt
                       else fdrop x pt)
            else fdrop x pt
        | NONE => fdrop x pt)
   | _ => fdrop x pt
End

Definition base_chk_def:
 base_chk check g0 pt label src g cond u =
   case u of
     EIf test dst z => is_thaw_of label z /\ check g cond test /\
                       then_chk check g0 [] pt src dst
   | _ => F
End

Definition chain_chk_def:
 chain_chk check g0 pt label src g cond u =
   (base_chk check g0 pt label src g cond u \/
    case (cond,u) of
      (EAnd a sc,EIf b u1 z) => is_thaw_of label z /\ check g a b /\
        chain_chk check g0 pt label src g sc u1
    | (ELet x a sc,ELet y b u1) => text_eqb x y /\ ~buriKLParse$bound g0 x /\
        ~text_eqb x label /\ check g a b /\
        chain_chk check g0 (chain_fact g g0 pt x a b) label src (x::g) sc u1
    | _ => F)
Termination
 WF_REL_TAC `measure (\(_,_,_,_,_,_,e,_). expr_size e)` >> simp [expr_size_def]
End

Definition share_rule_def:
 share_rule check g e0 e = case (e0,e) of
   (EIf cond x y,ELet label (EFreeze y') u) =>
     ~buriKLParse$bound g label /\ ~buriKLParse$bound g id_key /\ check g y y' /\
     chain_chk check g [] label x g cond u
 | _ => F
End

Definition share_rules_def:
 share_rules = [share_rule]
End

val _ = hide "esize";

Definition esize_def:
 (esize (ELam _ b) = SUC (esize b)) /\
 (esize (EFreeze b) = SUC (esize b)) /\
 (esize (EType b) = SUC (esize b)) /\
 (esize (EDefun _ _ b) = SUC (esize b)) /\
 (esize (ELet _ a b) = SUC (esize a + esize b)) /\
 (esize (EAnd a b) = SUC (esize a + esize b)) /\
 (esize (EOr a b) = SUC (esize a + esize b)) /\
 (esize (ETrap a b) = SUC (esize a + esize b)) /\
 (esize (EIf c a b) = SUC (esize c + esize a + esize b)) /\
 (esize (ECond cs) = SUC (esize_cl cs)) /\
 (esize (EApp h es) = SUC (esize h + esize_es es)) /\
 (esize (ECall _ es) = SUC (esize_es es)) /\
 (esize _ = 1) /\
 (esize_cl [] = 0) /\
 (esize_cl ((c,b)::cs) = esize c + esize b + esize_cl cs) /\
 (esize_es [] = 0) /\
 (esize_es (a::es) = esize a + esize_es es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => expr_size e
   | INR (INL cs) => expr1_size cs | INR (INR es) => expr3_size es)` >>
 simp [expr_size_def]
End

Definition check_share_def:
 check_share ps b0 b = fchk share_rules (SUC (esize b)) ps b0 b
End

Definition sx_p_def:
 sx_p = of_string "p"
End

Definition sx_G_def:
 sx_G = of_string "G"
End

Definition share_src_def:
 share_src = EIf (EVar sx_p) (ENum (NInt 0)) (ENum (NInt 1))
End

Definition share_ok_def:
 share_ok = ELet sx_G (EFreeze (ENum (NInt 1))) (EIf (EVar sx_p) (ENum (NInt 0)) (thaw_e sx_G))
End

Definition share_swap_def:
 share_swap = ELet sx_G (EFreeze (ENum (NInt 1))) (EIf (EVar sx_p) (thaw_e sx_G) (ENum (NInt 0)))
End

Definition share_thaw_other_def:
 share_thaw_other = ELet sx_G (EFreeze (ENum (NInt 1))) (EIf (EVar sx_p) (ENum (NInt 0)) (thaw_e sx_p))
End

Definition sx_V_def:
 sx_V = of_string "V"
End

Definition sx_W_def:
 sx_W = of_string "W"
End

Definition sx_S_def:
 sx_S = of_string "S"
End

Definition consp_def:
 consp e = ECall (of_string "cons?") [e]
End

Definition reuse_src_def:
 reuse_src branch = EIf (EAnd (consp (EVar sx_V)) (ELet sx_S (ECall tl_name [EVar sx_V]) (consp (EVar sx_S)))) branch (ENum (NInt 0))
End

Definition reuse_tgt_def:
 reuse_tgt =
 ELet sx_G (EFreeze (ENum (NInt 0))) (EIf (consp (EVar sx_V))
   (ELet sx_S (ECall tl_name [EVar sx_V]) (EIf (consp (EVar sx_S)) (EVar sx_S) (thaw_e sx_G))) (thaw_e sx_G))
End

Definition head_def:
 head e = case e of
   ENum _ => "num" | EStr _ => "str" | ESym _ => "sym" | EBool _ => "bool" | ENil => "nil"
 | EVar _ => "var" | ELam _ _ => "lambda" | ELet _ _ _ => "let" | EIf _ _ _ => "if"
 | EAnd _ _ => "and" | EOr _ _ => "or" | ECond _ => "cond" | ETrap _ _ => "trap"
 | EFreeze _ => "freeze" | EType _ => "type" | EDefun _ _ _ => "defun" | EApp _ _ => "app"
 | ECall _ _ => "call"
End

Definition chain_why_def:
 chain_why check g0 pt key src g cond tgt =
 let base = (case tgt of
   EIf test body z =>
     if ~is_thaw_of key z then "share: an else branch is not (thaw ElseN)"
     else if ~check g cond test then "share: a chain test differs"
     else if ~then_chk check g0 [] pt src body then "share: the then branch differs from the source's, reused paths included"
     else "share: base accepted"
   | _ => "share: not an unchained if") in
 case (cond,tgt) of
   (EAnd test sc,EIf test' u1 z) =>
   if is_thaw_of key z /\ check g test test' then chain_why check g0 pt key src g sc u1 else base
 | (ELet x rhs sc,ELet x' rhs' u1) =>
   if buriKLSyntax$text_eqb x x' /\ ~buriKLParse$bound g0 x /\ ~buriKLSyntax$text_eqb x key /\ check g rhs rhs'
   then chain_why check g0 (chain_fact g g0 pt x rhs rhs') key src (x::g) sc u1
   else "share: a chain let differs, or binds a name of the scope or ElseN"
 | _ => base
Termination
 WF_REL_TAC `measure (\(check,g0,pt,key,src,g,cond,tgt). expr_size cond)` >> simp [expr_size_def]
End

Definition share_why_def:
 share_why check g e0 e =
 case (e0,e) of
   (EIf cond src y,ELet key (EFreeze y') u) =>
   [if buriKLParse$bound g key then "share: ElseN is in scope"
    else if buriKLParse$bound g id_key then "share: the identity key is in scope"
    else if ~check g y y' then "share: the frozen else differs from the source's"
    else chain_why check g [] key src g cond u]
 | _ => []
End

Definition share_trace_args_def:
 (share_trace_args f g (a0::xs) (a::ys) =
    if fchk share_rules f g a0 a then share_trace_args f g xs ys else SOME ((g,a0),a)) /\
 (share_trace_args f g _ _ = NONE)
End

Definition share_trace_sub_def:
 share_trace_sub f g e0 e =
 let check = fchk share_rules f g in
 let binary = (\a0 a b0 b. if check a0 a then SOME ((g,b0),b) else SOME ((g,a0),a)) in
 case (e0,e) of
   (ELam x0 b0,ELam x b) => if buriKLSyntax$text_eqb x0 x then SOME ((x::g,b0),b) else NONE
 | (ELet x0 a0 b0,ELet x a b) =>
    if buriKLSyntax$text_eqb x0 x then
      if check a0 a then SOME ((x::g,b0),b) else SOME ((g,a0),a)
    else NONE
 | (EIf c0 a0 b0,EIf c a b) => if ~check c0 c then SOME ((g,c0),c) else binary a0 a b0 b
 | (EAnd a0 b0,EAnd a b) => binary a0 a b0 b
 | (EOr a0 b0,EOr a b) => binary a0 a b0 b
 | (ETrap a0 b0,ETrap a b) => binary a0 a b0 b
 | (EFreeze b0,EFreeze b) => SOME ((g,b0),b)
 | (EType b0,EType b) => SOME ((g,b0),b)
 | (EIf _ _ y,ELet key (EFreeze y') _) =>
    if ~buriKLParse$bound g key /\ ~buriKLParse$bound g id_key /\ ~check y y' then SOME ((g,y),y') else NONE
 | (ECall f0 l0,ECall f1 l) => if buriKLSyntax$text_eqb f0 f1 then share_trace_args f g l0 l else NONE
 | (EApp h0 l0,EApp h l) => if ~check h0 h then SOME ((g,h0),h) else share_trace_args f g l0 l
 | _ => NONE
End

Definition share_trace_def:
 (share_trace 0 g e0 e = ["out of fuel"]) /\
 (share_trace (SUC f) g e0 e =
  if fchk share_rules (SUC f) g e0 e then [] else
  let pathstr = head e0 ++ "/" ++ head e in
  let why = share_why (fchk share_rules f) g e0 e in
  case share_trace_sub f g e0 e of
    SOME ((g',a0),a) => pathstr :: (why ++ share_trace f g' a0 a)
  | NONE => (pathstr ++ " rejected here") :: why)
End

Datatype:
 sverdict = SAccepted (num list) | SRejected (num list) (string list) | SUnparsed
End

Definition judge_share_def:
 judge_share form witness =
 case (buriKLParse$parse [] (buriJitLowerStage0$to_value form),
       buriKLParse$parse [] (buriJitLowerStage0$to_value witness)) of
   (SOME (EDefun f ps b0),SOME (EDefun f' ps' b)) =>
   if buriKLSyntax$text_eqb f f' /\ forall2b buriKLSyntax$text_eqb ps ps' then
     if check_share ps b0 b then SAccepted f else SRejected f (share_trace (SUC (esize b)) ps b0 b)
   else SUnparsed
 | _ => SUnparsed
End

Definition judge_share_all_def:
 (judge_share_all (f::fs) (s::ss) = judge_share f s :: judge_share_all fs ss) /\
 (judge_share_all [] [] = []) /\
 (judge_share_all _ _ = [SUnparsed])
End

Definition show_name_def:
 show_name t = MAP (\n. CHR (n MOD 256)) t
End

Definition tally_share_def:
 tally_share fs ss =
 FOLDR (\v (((a,r),u),rs). case v of
   SAccepted _ => (((SUC a,r),u),rs)
 | SRejected f reasons => (((a,SUC r),u),(show_name f,reasons)::rs)
 | SUnparsed => (((a,r),SUC u),rs)) (((0,0),0),[]) (judge_share_all fs ss)
End

Definition kernel_thaw_form_def:
 kernel_thaw_form = XList [XSym "defun"; XSym "thaw"; XList [XSym "V3830"]; XList [XSym "V3830"]]
End

Definition share_rewrite_forms_def:
 share_rewrite_forms = [(XList [(XSym "defun");(XSym "shen.macros");(XList [(XSym "V7180")]);(XList [(XSym "let");(XSym "GoTo7181");(XList [(XSym "freeze");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "V7180")]);(XList [(XSym "let");(XSym "Select7195");(XList [(XSym "hd");(XSym "V7180")]);(XList [(XSym "let");(XSym "Select7196");(XList [(XSym "tl");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "defmacro");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.process-def");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "defcc");(XSym "Select7195")]);(XList [(XSym "shen.yacc->shen");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "u!");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "cons");(XSym "protect");(XList [(XSym "cons");(XList [(XSym "shen.make-uppercase");(XList [(XSym "hd");(XSym "Select7196")])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "error");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "simple-error");(XList [(XSym "cons");(XList [(XSym "shen.mkstr");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "output");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "pr");(XList [(XSym "cons");(XList [(XSym "shen.mkstr");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stoutput");(XList [])]);(XList [])])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "pr");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "cons");(XSym "pr");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stoutput");(XList [])]);(XList [])])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "make-string");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.mkstr");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "lineread");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "lineread");(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stinput");(XList [])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "input");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "input");(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stinput");(XList [])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "read");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "read");(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stinput");(XList [])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "input+");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.process-input+");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "read-byte");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "shen.process-read-byte")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "prolog?");(XSym "Select7195")]);(XList [(XSym "shen.call-prolog");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "defprolog");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.compile-prolog");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "datatype");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.process-datatype");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "@s");(XSym "Select7195")]);(XList [(XSym "shen.process-@s");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "synonyms");(XSym "Select7195")]);(XList [(XSym "shen.process-synonyms");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "nl");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "nl");(XList [(XSym "cons");(XInt (1));(XList [])])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "let");(XSym "Select7195")]);(XList [(XSym "shen.process-let");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "/.");(XSym "Select7195")]);(XList [(XSym "shen.process-lambda");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "cases");(XSym "Select7195")]);(XList [(XSym "shen.process-cases");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "time");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "shen.process-time");(XList [(XSym "hd");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "put");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7182");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7182")]);(XList [(XSym "let");(XSym "Select7184");(XList [(XSym "tl");(XSym "Select7182")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7184")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7184")])])])])])])])]);(XList [(XSym "let");(XSym "Select7183");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "cons");(XSym "put");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7183")]);(XList [(XSym "cons");(XList [(XSym "hd");(XList [(XSym "tl");(XSym "Select7183")])]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "value");(XList [(XSym "cons");(XSym "*property-vector*");(XList [])])]);(XList [])])])])])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "get");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7185");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7185")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7185")])])])])])]);(XList [(XSym "cons");(XSym "get");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "hd");(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "value");(XList [(XSym "cons");(XSym "*property-vector*");(XList [])])]);(XList [])])])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "unput");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7186");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7186")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7186")])])])])])]);(XList [(XSym "cons");(XSym "unput");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "hd");(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "value");(XList [(XSym "cons");(XSym "*property-vector*");(XList [])])]);(XList [])])])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "shen.@c");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "shen.rcons_form");(XList [(XSym "hd");(XSym "Select7196")])]);(XList [(XSym "let");(XSym "GoTo7188");(XList [(XSym "freeze");(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7187");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7187")]);(XList [(XSym "and");(XList [(XSym "cons?");(XList [(XSym "tl");(XSym "Select7187")])]);(XList [(XSym "element?");(XSym "Select7195");(XList [(XSym "cons");(XSym "@p");(XList [(XSym "cons");(XSym "@v");(XList [(XSym "cons");(XSym "append");(XList [(XSym "cons");(XSym "and");(XList [(XSym "cons");(XSym "or");(XList [(XSym "cons");(XSym "+");(XList [(XSym "cons");(XSym "*");(XList [(XSym "cons");(XSym "do");(XList [])])])])])])])])])])])])])]);(XList [(XSym "cons");(XSym "Select7195");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "shen.process-assoc");(XList [(XSym "cons");(XSym "Select7195");(XList [(XSym "tl");(XSym "Select7196")])])]);(XList [])])])]);(XList [(XSym "thaw");(XSym "GoTo7181")])])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "shen.@ch");(XSym "Select7195")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7193");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7194");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7193")]);(XList [(XSym "let");(XSym "Select7190");(XList [(XSym "tl");(XSym "Select7193")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7190")]);(XList [(XSym "let");(XSym "Select7192");(XList [(XSym "tl");(XSym "Select7190")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7192")]);(XList [(XSym "and");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7192")])]);(XList [(XSym "and");(XList [(XSym "=");(XList []);(XSym "Select7194")]);(XList [(XSym "=");(XList [(XSym "hd");(XSym "Select7190")]);(XList [(XSym "intern");(XStr [58])])])])])])])])])]);(XList [(XSym "let");(XSym "Select7191");(XList [(XSym "tl");(XSym "Select7193")]);(XList [(XSym "shen.cons-form-respect-modes");(XList [(XSym "cons");(XSym "-");(XList [(XSym "cons");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7193")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7191")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "+");(XList [(XSym "tl");(XSym "Select7191")])]);(XList [])])])]);(XList [])])])])]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XSym "Select7194")]);(XList [(XSym "shen.cons-form-respect-modes");(XSym "Select7193")]);(XList [(XSym "thaw");(XSym "GoTo7188")])])])])]);(XList [(XSym "thaw");(XSym "GoTo7188")])]);(XList [(XSym "thaw");(XSym "GoTo7188")])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])]);(XList [(XSym "thaw");(XSym "GoTo7181")])])])]);
 (XList [(XSym "defun");(XSym "shen.process-let");(XList [(XSym "V7213")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "cons?");(XSym "V7213")]);(XList [(XSym "let");(XSym "Select7214");(XList [(XSym "tl");(XSym "V7213")]);(XList [(XSym "and");(XList [(XSym "=");(XSym "let");(XList [(XSym "hd");(XSym "V7213")])]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7214")]);(XList [(XSym "let");(XSym "Select7216");(XList [(XSym "tl");(XSym "Select7214")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7216")]);(XList [(XSym "let");(XSym "Select7217");(XList [(XSym "tl");(XSym "Select7216")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7217")]);(XList [(XSym "cons?");(XList [(XSym "tl");(XSym "Select7217")])])])])])])])])])]);(XList [(XSym "let");(XSym "Select7215");(XList [(XSym "tl");(XSym "V7213")]);(XList [(XSym "cons");(XSym "let");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7215")]);(XList [(XSym "cons");(XList [(XSym "hd");(XList [(XSym "tl");(XSym "Select7215")])]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "let");(XList [(XSym "tl");(XList [(XSym "tl");(XSym "Select7215")])])]);(XList [])])])])])]);(XSym "V7213")])]);
 (XList [(XSym "defun");(XSym "shen.lambda-of-defun");(XList [(XSym "V7237")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "cons?");(XSym "V7237")]);(XList [(XSym "let");(XSym "Select7238");(XList [(XSym "tl");(XSym "V7237")]);(XList [(XSym "and");(XList [(XSym "=");(XSym "defun");(XList [(XSym "hd");(XSym "V7237")])]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7238")]);(XList [(XSym "let");(XSym "Select7240");(XList [(XSym "tl");(XSym "Select7238")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7240")]);(XList [(XSym "let");(XSym "Select7241");(XList [(XSym "hd");(XSym "Select7240")]);(XList [(XSym "let");(XSym "Select7242");(XList [(XSym "tl");(XSym "Select7240")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7241")]);(XList [(XSym "and");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7241")])]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7242")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7242")])])])])])])])])])])])])]);(XList [(XSym "let");(XSym "Select7239");(XList [(XSym "tl");(XSym "V7237")]);(XList [(XSym "eval");(XList [(XSym "cons");(XSym "/.");(XList [(XSym "cons");(XList [(XSym "hd");(XList [(XSym "hd");(XList [(XSym "tl");(XSym "Select7239")])])]);(XList [(XSym "tl");(XList [(XSym "tl");(XSym "Select7239")])])])])])]);(XList [(XSym "shen.f-error");(XSym "shen.lambda-of-defun")])])]);
 (XList [(XSym "defun");(XSym "shen.process-assoc");(XList [(XSym "V7275")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "cons?");(XSym "V7275")]);(XList [(XSym "let");(XSym "Select7276");(XList [(XSym "tl");(XSym "V7275")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7276")]);(XList [(XSym "let");(XSym "Select7279");(XList [(XSym "tl");(XSym "Select7276")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7279")]);(XList [(XSym "cons?");(XList [(XSym "tl");(XSym "Select7279")])])])])])])]);(XList [(XSym "let");(XSym "Select7277");(XList [(XSym "hd");(XSym "V7275")]);(XList [(XSym "let");(XSym "Select7278");(XList [(XSym "tl");(XSym "V7275")]);(XList [(XSym "cons");(XSym "Select7277");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7278")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "Select7277");(XList [(XSym "tl");(XSym "Select7278")])]);(XList [])])])])])]);(XSym "V7275")])])]
End

Definition share_rewrite_shares_def:
 share_rewrite_shares = [(XList [(XSym "defun");(XSym "shen.macros");(XList [(XSym "V7180")]);(XList [(XSym "let");(XSym "GoTo7181");(XList [(XSym "freeze");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "V7180")]);(XList [(XSym "let");(XSym "Select7195");(XList [(XSym "hd");(XSym "V7180")]);(XList [(XSym "let");(XSym "Select7196");(XList [(XSym "tl");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "defmacro");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.process-def");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "defcc");(XSym "Select7195")]);(XList [(XSym "shen.yacc->shen");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "u!");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "cons");(XSym "protect");(XList [(XSym "cons");(XList [(XSym "shen.make-uppercase");(XList [(XSym "hd");(XSym "Select7196")])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "error");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "simple-error");(XList [(XSym "cons");(XList [(XSym "shen.mkstr");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "output");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "pr");(XList [(XSym "cons");(XList [(XSym "shen.mkstr");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stoutput");(XList [])]);(XList [])])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "pr");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "cons");(XSym "pr");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stoutput");(XList [])]);(XList [])])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "make-string");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.mkstr");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "lineread");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "lineread");(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stinput");(XList [])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "input");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "input");(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stinput");(XList [])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "read");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "read");(XList [(XSym "cons");(XList [(XSym "cons");(XSym "stinput");(XList [])]);(XList [])])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "input+");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.process-input+");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "read-byte");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "shen.process-read-byte")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "prolog?");(XSym "Select7195")]);(XList [(XSym "shen.call-prolog");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "defprolog");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.compile-prolog");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "datatype");(XSym "Select7195")]);(XList [(XSym "cons?");(XSym "Select7196")])]);(XList [(XSym "shen.process-datatype");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "tl");(XSym "Select7196")])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "@s");(XSym "Select7195")]);(XList [(XSym "shen.process-@s");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "synonyms");(XSym "Select7195")]);(XList [(XSym "shen.process-synonyms");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "nl");(XSym "Select7195")]);(XList [(XSym "=");(XList []);(XSym "Select7196")])]);(XList [(XSym "cons");(XSym "nl");(XList [(XSym "cons");(XInt (1));(XList [])])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "let");(XSym "Select7195")]);(XList [(XSym "shen.process-let");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "/.");(XSym "Select7195")]);(XList [(XSym "shen.process-lambda");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "cases");(XSym "Select7195")]);(XList [(XSym "shen.process-cases");(XSym "V7180")]);(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "time");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "shen.process-time");(XList [(XSym "hd");(XSym "Select7196")])]);(XList [(XSym "let");(XSym "stage0.lower.else1");(XList [(XSym "freeze");(XList [(XSym "let");(XSym "stage0.lower.else2");(XList [(XSym "freeze");(XList [(XSym "let");(XSym "stage0.lower.else3");(XList [(XSym "freeze");(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "=");(XSym "shen.@c");(XSym "Select7195")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7196")])])])]);(XList [(XSym "shen.rcons_form");(XList [(XSym "hd");(XSym "Select7196")])]);(XList [(XSym "let");(XSym "GoTo7188");(XList [(XSym "freeze");(XList [(XSym "if");(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7187");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "and");(XList [(XSym "cons?");(XSym "Select7187")]);(XList [(XSym "and");(XList [(XSym "cons?");(XList [(XSym "tl");(XSym "Select7187")])]);(XList [(XSym "element?");(XSym "Select7195");(XList [(XSym "cons");(XSym "@p");(XList [(XSym "cons");(XSym "@v");(XList [(XSym "cons");(XSym "append");(XList [(XSym "cons");(XSym "and");(XList [(XSym "cons");(XSym "or");(XList [(XSym "cons");(XSym "+");(XList [(XSym "cons");(XSym "*");(XList [(XSym "cons");(XSym "do");(XList [])])])])])])])])])])])])])]);(XList [(XSym "cons");(XSym "Select7195");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "shen.process-assoc");(XList [(XSym "cons");(XSym "Select7195");(XList [(XSym "tl");(XSym "Select7196")])])]);(XList [])])])]);(XList [(XSym "thaw");(XSym "GoTo7181")])])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "shen.@ch");(XSym "Select7195")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7193");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7194");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "let");(XSym "stage0.lower.else4");(XList [(XSym "freeze");(XList [(XSym "if");(XList [(XSym "=");(XList []);(XSym "Select7194")]);(XList [(XSym "shen.cons-form-respect-modes");(XSym "Select7193")]);(XList [(XSym "thaw");(XSym "GoTo7188")])])]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7193")]);(XList [(XSym "let");(XSym "Select7190");(XList [(XSym "tl");(XSym "Select7193")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7190")]);(XList [(XSym "let");(XSym "Select7192");(XList [(XSym "tl");(XSym "Select7190")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7192")]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7192")])]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XSym "Select7194")]);(XList [(XSym "if");(XList [(XSym "=");(XList [(XSym "hd");(XSym "Select7190")]);(XList [(XSym "intern");(XStr [58])])]);(XList [(XSym "let");(XSym "Select7191");(XSym "Select7190");(XList [(XSym "shen.cons-form-respect-modes");(XList [(XSym "cons");(XSym "-");(XList [(XSym "cons");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7193")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7191")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "+");(XSym "Select7192")]);(XList [])])])]);(XList [])])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else4")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else4")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else4")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else4")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else4")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else4")])])])])]);(XList [(XSym "thaw");(XSym "GoTo7188")])]);(XList [(XSym "thaw");(XSym "GoTo7188")])])])])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "unput");(XSym "Select7195")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7186");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7186")]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7186")])]);(XList [(XSym "cons");(XSym "unput");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7186")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "value");(XList [(XSym "cons");(XSym "*property-vector*");(XList [])])]);(XList [])])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else3")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else3")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else3")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else3")])])])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "get");(XSym "Select7195")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7185");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7185")]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7185")])]);(XList [(XSym "cons");(XSym "get");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7185")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "value");(XList [(XSym "cons");(XSym "*property-vector*");(XList [])])]);(XList [])])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else2")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else2")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else2")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else2")])])])]);(XList [(XSym "if");(XList [(XSym "=");(XSym "put");(XSym "Select7195")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7196")]);(XList [(XSym "let");(XSym "Select7182");(XList [(XSym "tl");(XSym "Select7196")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7182")]);(XList [(XSym "let");(XSym "Select7184");(XList [(XSym "tl");(XSym "Select7182")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7184")]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7184")])]);(XList [(XSym "let");(XSym "Select7183");(XSym "Select7182");(XList [(XSym "cons");(XSym "put");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7196")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7183")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7184")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "value");(XList [(XSym "cons");(XSym "*property-vector*");(XList [])])]);(XList [])])])])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])])])])])])])])])])])])])])])])])])])])])])])])])]);(XList [(XSym "thaw");(XSym "GoTo7181")])])])]);
 (XList [(XSym "defun");(XSym "shen.process-let");(XList [(XSym "V7213")]);(XList [(XSym "let");(XSym "stage0.lower.else1");(XList [(XSym "freeze");(XSym "V7213")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "V7213")]);(XList [(XSym "let");(XSym "Select7214");(XList [(XSym "tl");(XSym "V7213")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "let");(XList [(XSym "hd");(XSym "V7213")])]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7214")]);(XList [(XSym "let");(XSym "Select7216");(XList [(XSym "tl");(XSym "Select7214")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7216")]);(XList [(XSym "let");(XSym "Select7217");(XList [(XSym "tl");(XSym "Select7216")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7217")]);(XList [(XSym "if");(XList [(XSym "cons?");(XList [(XSym "tl");(XSym "Select7217")])]);(XList [(XSym "let");(XSym "Select7215");(XSym "Select7214");(XList [(XSym "cons");(XSym "let");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7215")]);(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7216")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "let");(XSym "Select7217")]);(XList [])])])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])])]);
 (XList [(XSym "defun");(XSym "shen.lambda-of-defun");(XList [(XSym "V7237")]);(XList [(XSym "let");(XSym "stage0.lower.else1");(XList [(XSym "freeze");(XList [(XSym "shen.f-error");(XSym "shen.lambda-of-defun")])]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "V7237")]);(XList [(XSym "let");(XSym "Select7238");(XList [(XSym "tl");(XSym "V7237")]);(XList [(XSym "if");(XList [(XSym "=");(XSym "defun");(XList [(XSym "hd");(XSym "V7237")])]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7238")]);(XList [(XSym "let");(XSym "Select7240");(XList [(XSym "tl");(XSym "Select7238")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7240")]);(XList [(XSym "let");(XSym "Select7241");(XList [(XSym "hd");(XSym "Select7240")]);(XList [(XSym "let");(XSym "Select7242");(XList [(XSym "tl");(XSym "Select7240")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7241")]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7241")])]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7242")]);(XList [(XSym "if");(XList [(XSym "=");(XList []);(XList [(XSym "tl");(XSym "Select7242")])]);(XList [(XSym "let");(XSym "Select7239");(XSym "Select7238");(XList [(XSym "eval");(XList [(XSym "cons");(XSym "/.");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7241")]);(XSym "Select7242")])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])])]);
 (XList [(XSym "defun");(XSym "shen.process-assoc");(XList [(XSym "V7275")]);(XList [(XSym "let");(XSym "stage0.lower.else1");(XList [(XSym "freeze");(XSym "V7275")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "V7275")]);(XList [(XSym "let");(XSym "Select7276");(XList [(XSym "tl");(XSym "V7275")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7276")]);(XList [(XSym "let");(XSym "Select7279");(XList [(XSym "tl");(XSym "Select7276")]);(XList [(XSym "if");(XList [(XSym "cons?");(XSym "Select7279")]);(XList [(XSym "if");(XList [(XSym "cons?");(XList [(XSym "tl");(XSym "Select7279")])]);(XList [(XSym "let");(XSym "Select7277");(XList [(XSym "hd");(XSym "V7275")]);(XList [(XSym "let");(XSym "Select7278");(XSym "Select7276");(XList [(XSym "cons");(XSym "Select7277");(XList [(XSym "cons");(XList [(XSym "hd");(XSym "Select7278")]);(XList [(XSym "cons");(XList [(XSym "cons");(XSym "Select7277");(XSym "Select7279")]);(XList [])])])])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])]);(XList [(XSym "thaw");(XSym "stage0.lower.else1")])])])])]
End

Definition andRs_def:
 andRs m = REPLICATE m KAndR
End

Definition hd_tl_def:
 hd_tl s <=>
   buriKLValue$lookup hd_name s.gfuns = SOME (FPrim PHd) /\
   buriKLValue$lookup tl_name s.gfuns = SOME (FPrim PTl)
End

Definition FactsAll_def:
 FactsAll Pf rho <=>
   !y p. MEM (y,p) Pf ==>
     ?v vb. buriKLValue$lookup y rho = SOME v /\
            buriKLValue$lookup (FST p) rho = SOME vb /\
            pops vb (SND p) = SOME v
End

Definition ThenInv_def:
 ThenInv sealed D k w g Ps Pt rho0 rho <=>
   buriJitKRef$wf_world w /\
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w g rho0 rho /\
   FactsAll Ps rho0 /\ FactsAll Pt rho
End

Definition CRel_def:
 CRel sealed D k w X Y rho0 rho0i cond rhoi U m <=>
   !j w' ks0 ks s0 s. j <= k ==> buriJitKRef$wext w w' ==>
     buriJitKRef$KRel sealed D j w' ks0 ks ==>
     buriJitKRef$SRel sealed D j w' s0 s ==>
     buriJitKRef$ObsT sealed j w'
       <|ctl := Eval rho0i cond; kont := andRs m ++ (KIf X Y rho0 :: ks0); mem := s0|>
       <|ctl := Eval rhoi U; kont := ks; mem := s|>
End

Definition chain_hyps_def:
 chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g rho0i rhoi <=>
   buriJitKRef$wf_world w /\
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w g rho0i rhoi /\
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w g0 rho0 rhoi /\
   buriKLValue$lookup G rhoi = SOME (VFrozen Y' rT) /\
   buriJitKRef$ERel sealed D k w rho0 Y rT Y' /\
   FactsAll Pt rhoi /\ (!y p. MEM (y,p) Pt ==> MEM (FST p) g0)
End

Definition cx_G_def:
 cx_G = buriKLSyntax$of_string "G"
End

Definition cx_src_def:
 cx_src = EIf (EBool F) (ENum (NInt 0)) (ENum (NInt 1))
End

Definition cx_tgt_def:
 cx_tgt = ELet cx_G (EFreeze (ENum (NInt 1)))
             (EIf (EBool F) (ENum (NInt 0)) (thaw_e cx_G))
End

Definition cx_rec_def:
 cx_rec (g:num list list) a b =
   (buriJitFrontCheck$expr_eqb a b /\ IS_SOME (buriJitLowerRel$lit_val b))
End

Definition cx_s_def:
 cx_s = <| heap := []; gvals := []; gfuns := D_hp |>
End

Definition cx_kif_def:
 cx_kif = KIf (ENum (NInt 0)) (ENum (NInt 1)) []
End

Definition cx_det_def:
 cx_det = [<| ctl := Eval [] cx_src; kont := []; mem := cx_s |>;
           <| ctl := Eval [] (EBool F); kont := [cx_kif]; mem := cx_s |>;
           <| ctl := Ret (VBool F); kont := [cx_kif]; mem := cx_s |>;
           <| ctl := Eval [] (ENum (NInt 1)); kont := []; mem := cx_s |>;
           <| ctl := Ret (VNum (NInt 1)); kont := []; mem := cx_s |>]
End

Definition cx_inv_def:
 cx_inv sealed c =
   (MEM c cx_det \/
    ?x. (?r. (jit_rules sealed).resource_exn r = SOME x) /\
        MEM c [<| ctl := Throw x; kont := [cx_kif]; mem := cx_s |>;
               <| ctl := Throw x; kont := []; mem := cx_s |>])
End

Definition kernel_thaw_def:
 kernel_thaw tp = FUser [tp] (EApp (EVar tp) [])
End

Definition share_sealed_def:
 share_sealed = [thaw_name; hd_name; tl_name]
End
Definition hx_V_def:
 hx_V = of_string "V"
End
Definition hx_S_def:
 hx_S = of_string "S"
End
Definition hx_G_def:
 hx_G = of_string "G"
End
Definition hx_O_def:
 hx_O = of_string "Old"
End
Definition hx_Z_def:
 hx_Z = of_string "Z"
End
Definition hx_c_def:
 hx_c = of_string "hx-counter"
End
Definition hx_tp_def:
 hx_tp = of_string "X"
End
Definition hx_op_def:
 hx_op flag = if flag then hd_name else tl_name
End
Definition hx_prim_def:
 hx_prim flag = if flag then PHd else PTl
End
Definition hx_D_def:
 hx_D flag = [(thaw_name, kernel_thaw hx_tp);
              (hx_op (~flag), FPrim (hx_prim (~flag)))]
End
Definition hx_src_def:
 hx_src flag =
   EIf (ELet hx_S (ECall (hx_op flag) [EVar hx_V]) (EBool T))
       (ECall (hx_op flag) [EVar hx_V]) (ENum (NInt 0))
End
Definition hx_tgt_def:
 hx_tgt flag =
   ELet hx_G (EFreeze (ENum (NInt 0)))
     (ELet hx_S (ECall (hx_op flag) [EVar hx_V])
       (EIf (EBool T) (EVar hx_S) (thaw_e hx_G)))
End
Definition hx_rec_def:
 hx_rec g a b = (buriJitFrontCheck$expr_eqb a b /\ buriJitKRef$scoped g a)
End
Definition hx_body_def:
 hx_body = ELet hx_O (ECall (of_string "value") [ESym hx_c])
   (ELet hx_Z (ECall (of_string "set") [ESym hx_c; ENum (NInt 1)]) (EVar hx_O))
End
Definition hx_s_def:
 hx_s flag = <|heap := []; gvals := [(hx_c, buriKLValue$VNum (NInt 0))];
   gfuns := [(thaw_name, kernel_thaw hx_tp);
             (hx_op (~flag), FPrim (hx_prim (~flag)));
             (hx_op flag, FUser [hx_tp] hx_body);
             (of_string "value", FPrim PValue);
             (of_string "set", FPrim PSet)]|>
End
Definition hx_rho_def:
 hx_rho = [(hx_V, buriKLValue$VNil)]
End
Definition reach_def:
 (reach 0 c = NONE) /\
 (reach (SUC n) c =
   case next_r (jit_rules share_sealed) jit_profile c of
     MTau c1 => OPTION_MAP (CONS c) (reach n c1)
   | _ => SOME [c])
End
Definition hx_inv_def:
 hx_inv l c <=> MEM c l \/
   ?x ks s. c = <|ctl := Throw x; kont := ks; mem := s|> /\
            EVERY buriJitKRefBase$nontrap ks
End
Definition ret_one_def:
 ret_one c = (case (c.ctl,c.kont) of
   (Ret v,[]) => (v = buriKLValue$VNum (NInt 1))
 | _ => T)
End
Definition D_share_def:
 D_share tp = [(thaw_name, kernel_thaw tp); (hd_name, FPrim PHd); (tl_name, FPrim PTl)]
End

val goals = [
("share_rejects_swap", ``check_share [sx_p] share_src share_swap = F``),
 ("share_rejects_thaw_other", ``check_share [sx_p] share_src share_thaw_other = F``),
 ("share_accepts_basic", ``check_share [sx_p] share_src share_ok = T``),
 ("share_reuse_rejects_wrong_op", ``check_share [sx_V; sx_W]
    (reuse_src (ECall hd_name [EVar sx_V])) reuse_tgt = F``),
 ("share_reuse_rejects_wrong_base", ``check_share [sx_V; sx_W]
    (reuse_src (ECall tl_name [EVar sx_W])) reuse_tgt = F``),
 ("share_reuse_accepts", ``check_share [sx_V; sx_W]
    (reuse_src (ECall tl_name [EVar sx_V])) reuse_tgt = T``),
 ("kernel_thaw_parses", ``buriKLParse$parse [] (buriJitLowerStage0$to_value kernel_thaw_form) =
    SOME (EDefun thaw_name [of_string "V3830"] (EApp (EVar (of_string "V3830")) []))``),
 ("share_rewrites_validated", ``judge_share_all share_rewrite_forms share_rewrite_shares =
    [SAccepted (of_string "shen.macros"); SAccepted (of_string "shen.process-let");
     SAccepted (of_string "shen.lambda-of-defun"); SAccepted (of_string "shen.process-assoc")]``),
("front_hyps", ``!sealed D. D_wf sealed D ==> FrontHyps sealed D``),
("SRel_with_cell_tgt", ``!sealed D k w s0 s.
 SRel sealed D k w s0 s ==> SRel sealed D k w s0 (with_cell s)``),
("srun_throw_frames", ``!sealed Fs x ks s.
 EVERY buriJitKRefBase$nontrap Fs = T ==>
 srun sealed <|ctl := Throw x; kont := Fs ++ ks; mem := s|> []
             <|ctl := Throw x; kont := ks; mem := s|>``),
("obs_throw_tgt", ``!sealed k w x ks0 ks s0 s f.
 buriJitKRefBase$nontrap f = T ==>
 ObsT sealed k w <|ctl := Throw x; kont := ks0; mem := s0|>
                 <|ctl := Throw x; kont := ks; mem := s|> ==>
 ObsT sealed (SUC k) w <|ctl := Throw x; kont := ks0; mem := s0|>
                       <|ctl := Throw x; kont := f::ks; mem := s|>``),
("throw_pop", ``!sealed D k w ks0 ks Fs0 Fs.
 KRel sealed D k w ks0 ks ==> EVERY buriJitKRefBase$nontrap Fs0 = T ==>
 EVERY buriJitKRefBase$nontrap Fs = T ==>
 !j w' x s0 s. j <= k ==> wext w w' ==> SRel sealed D j w' s0 s ==>
 ObsT sealed j w' <|ctl := Throw x; kont := Fs0 ++ ks0; mem := s0|>
                  <|ctl := Throw x; kont := Fs ++ ks; mem := s|>``),
("krel_build", ``!sealed D k w ks0 ks Fs0 f.
 KRel sealed D k w ks0 ks ==> EVERY buriJitKRefBase$nontrap Fs0 = T ==>
 buriJitKRefBase$nontrap f = T ==>
 (!j w' v0 v s0 s c1. SUC j <= k ==> wext w w' ==>
   VRel sealed D (SUC j) w' v0 v ==> SRel sealed D (SUC j) w' s0 s ==>
   next_r (jit_rules sealed) jit_profile <|ctl := Ret v; kont := f::ks; mem := s|> = MTau c1 ==>
   ?c0'. srun sealed <|ctl := Ret v0; kont := Fs0 ++ ks0; mem := s0|> [] c0' /\
         ObsT sealed j w' c0' c1) ==>
 (!v s. ?c1. next_r (jit_rules sealed) jit_profile
             <|ctl := Ret v; kont := f::ks; mem := s|> = MTau c1) ==>
 KRel sealed D k w (Fs0 ++ ks0) (f::ks)``),
("tgt_tau", ``!sealed k w c0 c c1.
 running_state c0 = T ==> next_r (jit_rules sealed) jit_profile c = MTau c1 ==>
 (!x. ObsT sealed k w <|ctl := Throw x; kont := c0.kont; mem := c0.mem|>
                       <|ctl := Throw x; kont := c.kont; mem := c.mem|>) ==>
 ObsT sealed k w c0 c1 ==> ObsT sealed (SUC k) w c0 c``),
("nontrap_andRs", ``!m f. buriJitKRefBase$nontrap f = T ==>
 EVERY buriJitKRefBase$nontrap (andRs m ++ [f]) = T``),
("stack_eq", ``!m f ks0. andRs m ++ (f::ks0) = (andRs m ++ [f]) ++ ks0``),
("srun_andRs", ``!sealed m b ks s.
 srun sealed <|ctl := Ret (buriKLValue$VBool b); kont := andRs m ++ ks; mem := s|> []
             <|ctl := Ret (buriKLValue$VBool b); kont := ks; mem := s|>``),
("src_ret", ``!sealed m X Y rho0 ks0 v s0.
 case buriJitKRefBase$asbool v of
   SOME T => srun sealed <|ctl := Ret v; kont := andRs m ++ (KIf X Y rho0::ks0); mem := s0|> []
                         <|ctl := Eval rho0 X; kont := ks0; mem := s0|>
 | SOME F => srun sealed <|ctl := Ret v; kont := andRs m ++ (KIf X Y rho0::ks0); mem := s0|> []
                         <|ctl := Eval rho0 Y; kont := ks0; mem := s0|>
 | NONE => srun sealed <|ctl := Ret v; kont := andRs m ++ (KIf X Y rho0::ks0); mem := s0|> []
                       <|ctl := Throw XNotBoolean; kont := ks0; mem := s0|>``),
("thaw_erel", ``!sealed D tp.
 MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
 !k w rho0 Y rhoi G Y' rT.
 buriKLValue$lookup G rhoi = SOME (VFrozen Y' rT) ==>
 ERel sealed D k w rho0 Y rT Y' ==> ERel sealed D k w rho0 Y rhoi (thaw_e G)``),
("kif_base", ``!sealed D k w m X Y rho0 X' G rhoi K0 K.
   buriJitKRef$KRel sealed D k w K0 K ==>
   (!j w'. j <= k ==> buriJitKRef$wext w w' ==> buriJitKRef$ERel sealed D j w' rho0 X rhoi X') ==>
   (!j w'. j <= k ==> buriJitKRef$wext w w' ==> buriJitKRef$ERel sealed D j w' rho0 Y rhoi (thaw_e G)) ==>
   buriJitKRef$KRel sealed D k w (andRs m ++ (KIf X Y rho0 :: K0))
                       (KIf X' (thaw_e G) rhoi :: K)``),
 ("kand_frame", ``!sealed D k w m X Y rho0 G rhoi rho0i Sc U K0 K.
   buriJitKRef$KRel sealed D k w K0 K ==>
   (!j w'. j <= k ==> buriJitKRef$wext w w' ==> buriJitKRef$ERel sealed D j w' rho0 Y rhoi (thaw_e G)) ==>
   (!j w' s0 s. j <= k ==> buriJitKRef$wext w w' ==> buriJitKRef$SRel sealed D j w' s0 s ==>
      buriJitKRef$ObsT sealed j w'
        <|ctl := Eval rho0i Sc; kont := andRs (SUC m) ++ (KIf X Y rho0 :: K0); mem := s0|>
        <|ctl := Eval rhoi U; kont := K; mem := s|>) ==>
   buriJitKRef$KRel sealed D k w (KAnd Sc rho0i :: (andRs m ++ (KIf X Y rho0 :: K0)))
                       (KIf U (thaw_e G) rhoi :: K)``),
 ("bound_false", ``!g x. (buriKLParse$bound g x = F) ==> ~MEM x g``),
 ("EnvRel_cons_r", ``!sealed D k w g x v r0 r.
   ~MEM x g ==>
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w g r0 r ==>
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w g r0 ((x,v)::r)``),
 ("EnvRel_cons_same", ``!sealed D k w g x v0 v r0 r.
   buriJitKRef$VRel sealed D k w v0 v ==>
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w g r0 r ==>
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w (x::g) ((x,v0)::r0) ((x,v)::r)``),
 ("hd_tl_src", ``!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   !k w s0 s. buriJitKRef$SRel sealed D k w s0 s ==> hd_tl s0``),
 ("hd_tl_tgt", ``!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   !k w s0 s. buriJitKRef$SRel sealed D k w s0 s ==> hd_tl s``),
 ("op_of_some", ``!f flag. (op_of f = SOME flag) ==> (f = if flag then hd_name else tl_name)``),
("prim_pop_next", ``!sealed flag v rho kont0 s. hd_tl s ==>
  next_r (jit_rules sealed) jit_profile
    <|ctl := Ret v; kont := KCallArgs (if flag then hd_name else tl_name) [] [] rho :: kont0; mem := s|> =
  MTau (case pop flag v of
    SOME a => <|ctl := Ret a; kont := kont0; mem := s|>
  | NONE => <|ctl := Throw (XPrim (if flag then PHd else PTl)); kont := kont0; mem := s|>)``),
("pops_app", ``!ops0 ops v. pops v (ops0 ++ ops) =
  (case pops v ops0 of SOME v' => pops v' ops | NONE => NONE)``),
("VRel_pop", ``!sealed D flag k w v0 v. buriJitKRef$VRel sealed D k w v0 v ==>
  (case (pop flag v0,pop flag v) of
     (SOME a0,SOME a) => buriJitKRef$VRel sealed D k w a0 a
   | (NONE,NONE) => T | _ => F)``),
("VRel_pops", ``!sealed D ops k w v0 v a. buriJitKRef$VRel sealed D k w v0 v ==>
  pops v ops = SOME a ==> ?a0. pops v0 ops = SOME a0 /\ buriJitKRef$VRel sealed D k w a0 a``),
("src_path", ``!sealed e x ops rho vx v kont0 s. path_of e = SOME (x,ops) ==>
  buriKLValue$lookup x rho = SOME vx ==> pops vx ops = SOME v ==> hd_tl s ==>
  buriJitKRef$srun sealed <|ctl := Eval rho e; kont := kont0; mem := s|> []
    <|ctl := Ret v; kont := kont0; mem := s|>``),
("flookup_in", ``!y Pf p. flookup y Pf = SOME p ==> MEM (y,p) Pf``),
("lookup_other", ``!y x (v:'a) rho. text_eqb y x = F ==>
  buriKLValue$lookup y ((x,v)::rho) = buriKLValue$lookup y rho``),
("FactsAll_nil", ``!rho. FactsAll [] rho``),
("fdrop_in", ``!x Pf y p. MEM (y,p) (fdrop x Pf) ==>
  MEM (y,p) Pf /\ text_eqb y x = F /\ text_eqb (FST p) x = F``),
("FactsAll_drop", ``!Pf rho x v. FactsAll Pf rho ==> FactsAll (fdrop x Pf) ((x,v)::rho)``),
("FactsAll_add", ``!Pf rho x v b ops vb. FactsAll Pf rho ==>
  buriKLValue$lookup b rho = SOME vb ==> pops vb ops = SOME v ==>
  text_eqb b x = F ==> FactsAll ((x,(b,ops))::fdrop x Pf) ((x,v)::rho)``),
("FactsAll_incl", ``!P1 P2 rho. (!entry. MEM entry P1 ==> MEM entry P2) ==>
  FactsAll P2 rho ==> FactsAll P1 rho``),
("path_eqb_eq", “!p q. path_eqb p q = T ==> p = q”),
 ("bound_in", “!g x. buriKLParse$bound g x = T ==> MEM x g”),
 ("canon_val", “!Pf rho e x ops b ops'.
   FactsAll Pf rho ==> path_of e = SOME (x,ops) ==> canon Pf e = SOME (b,ops') ==>
   !vb v. buriKLValue$lookup b rho = SOME vb ==> pops vb ops' = SOME v ==>
   ?vx. buriKLValue$lookup x rho = SOME vx /\ pops vx ops = SOME v”),
 ("ThenInv_mono", “!sealed D k j w w' g Ps Pt r0 r.
   j <= k ==> wext w w' ==> ThenInv sealed D k w g Ps Pt r0 r ==>
   ThenInv sealed D j w' g Ps Pt r0 r”),
 ("reuse_path_vals", “!sealed D k w g Ps Pt rho0 rho X y p.
   ThenInv sealed D k w g Ps Pt rho0 rho ==> reuse_path g Ps Pt X (EVar y) = SOME p ==>
   ?x ops vx v0 v vb0 vb.
     path_of X = SOME (x,ops) /\ buriKLValue$lookup x rho0 = SOME vx /\
     pops vx ops = SOME v0 /\ buriKLValue$lookup y rho = SOME v /\
     buriJitKRef$VRel sealed D k w v0 v /\
     buriKLValue$lookup (FST p) rho0 = SOME vb0 /\ pops vb0 (SND p) = SOME v0 /\
     buriKLValue$lookup (FST p) rho = SOME vb /\ pops vb (SND p) = SOME v”),
 ("thr", “!sealed D k w k0 k1 s0 s.
   buriJitKRef$KRel sealed D k w k0 k1 ==> buriJitKRef$SRel sealed D k w s0 s ==>
   !fs j x. EVERY buriJitKRefBase$nontrap fs = T ==> j <= k ==>
   buriJitKRef$ObsT sealed j w <|ctl := Throw x; kont := k0; mem := s0|>
                              <|ctl := Throw x; kont := fs ++ k1; mem := s|>”),
 ("ERel_reuse_var", “!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   !k w g Ps Pt rho0 rho X y p.
   ThenInv sealed D k w g Ps Pt rho0 rho ==> reuse_path g Ps Pt X (EVar y) = SOME p ==>
   buriJitKRef$ERel sealed D k w rho0 X rho (EVar y)”),
 ("EnvRel_cons_same'", “!sealed D k w g x v0 v r0 r.
   buriJitKRef$VRel sealed D k w v0 v ==>
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w g r0 r ==>
   buriJitKRef$EnvRel_with (buriJitKRef$VRel sealed D k) w (x::g) ((x,v0)::r0) ((x,v)::r)”),
 ("ERel_reuse_let", “!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   !k w g Ps Pt rho0 rho x a b0 y b p.
   ThenInv sealed D k w g Ps Pt rho0 rho ==> reuse_path g Ps Pt a (EVar y) = SOME p ==>
   buriKLSyntax$text_eqb (FST p) x = F ==>
   (!j w' v0 v. j <= k ==> wext w w' ==>
     ThenInv sealed D j w' (x::g) ((x,p)::fdrop x Ps) ((x,p)::fdrop x Pt)
       ((x,v0)::rho0) ((x,v)::rho) ==>
     buriJitKRef$ERel sealed D j w' ((x,v0)::rho0) b0 ((x,v)::rho) b) ==>
   buriJitKRef$ERel sealed D k w rho0 (ELet x a b0) rho (ELet x (EVar y) b)”),
 ("fund_below_all", “!sealed D. buriJitKRef$D_wf sealed D ==> !k. buriJitKRef$fund_below sealed D k”),
 ("then_head", “!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   !check. chk_sound sealed D check ==> !X X' g Ps Pt k w rho0 rho.
   (check g X X' \/ reuse_var g Ps Pt X X') = T ==>
   ThenInv sealed D k w g Ps Pt rho0 rho ==> buriJitKRef$ERel sealed D k w rho0 X rho X'”),
 ("then_sound", “!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   buriJitKRef$D_wf sealed D ==> !check. chk_sound sealed D check ==>
   !X X' g Ps Pt. then_chk check g Ps Pt X X' = T ==> !k w rho0 rho.
   ThenInv sealed D k w g Ps Pt rho0 rho ==> buriJitKRef$ERel sealed D k w rho0 X rho X'”),
("chain_hyps_mono", “!sealed D g0 G Y Y' rT rho0 k j w w' Pt g r0 r.
   j <= k ==> buriJitKRef$wext w w' ==>
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g r0 r ==>
   chain_hyps sealed D g0 G Y Y' rT rho0 j w' Pt g r0 r”),
 ("thaw_from_hyps", “!sealed D tp.
   MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
   !g0 G Y Y' rT rho0 k w Pt g r0 r.
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g r0 r ==>
   !j w'. j <= k ==> buriJitKRef$wext w w' ==>
   buriJitKRef$ERel sealed D j w' rho0 Y r (thaw_e G)”),
 ("then_from_hyps", “!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   D_wf sealed D ==> !check. chk_sound sealed D check ==>
   !g0 G X Y Y' rT rho0 k w Pt g r0 r X'.
   then_chk check g0 [] Pt X X' ==>
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g r0 r ==>
   !j w'. j <= k ==> buriJitKRef$wext w w' ==>
   buriJitKRef$ERel sealed D j w' rho0 X r X'”),
 ("is_thaw_of_eq", “!G Z. is_thaw_of G Z ==> Z = thaw_e G”),
 ("chain_thr", “!sealed D X Y rho0 j w' m ks0 ks s0 s Fs x.
   buriJitKRef$KRel sealed D j w' ks0 ks ==>
   buriJitKRef$SRel sealed D j w' s0 s ==>
   EVERY buriJitKRefBase$nontrap Fs ==>
   !i. i <= j ==> buriJitKRef$ObsT sealed i w'
     <|ctl := Throw x; kont := andRs m ++ (KIf X Y rho0 :: ks0); mem := s0|>
     <|ctl := Throw x; kont := Fs ++ ks; mem := s|>”),
 ("chain_base", “!sealed D tp.
   MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   D_wf sealed D ==> !check. chk_sound sealed D check ==>
   !g0 G X Y Y' rT rho0 k w m Pt g rho0i rhoi cond U.
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g rho0i rhoi ==>
   base_chk check g0 Pt G X g cond U ==>
   CRel sealed D k w X Y rho0 rho0i cond rhoi U m”),
 ("chain_and", “!sealed D tp.
   MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
   !check. chk_sound sealed D check ==>
   !g0 G X Y Y' rT rho0 k w m Pt g rho0i rhoi test Sc U1 test' Z.
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g rho0i rhoi ==>
   is_thaw_of G Z ==> check g test test' ==>
   CRel sealed D k w X Y rho0 rho0i Sc rhoi U1 (SUC m) ==>
   CRel sealed D k w X Y rho0 rho0i (EAnd test Sc) rhoi (EIf test' U1 Z) m”),
 ("chain_let", “!sealed D check. chk_sound sealed D check ==>
   !g0 G X Y Y' rT rho0 k w m Pt g rho0i rhoi x rhs Sc rhs' U1.
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g rho0i rhoi ==>
   ~buriKLParse$bound g0 x ==> ~buriKLSyntax$text_eqb x G ==> check g rhs rhs' ==>
   (!k' w' v0 v. k' <= k ==> buriJitKRef$wext w w' ==>
     chain_hyps sealed D g0 G Y Y' rT rho0 k' w' (fdrop x Pt) (x::g)
       ((x,v0)::rho0i) ((x,v)::rhoi) ==>
     CRel sealed D k' w' X Y rho0 ((x,v0)::rho0i) Sc ((x,v)::rhoi) U1 m) ==>
   CRel sealed D k w X Y rho0 rho0i (ELet x rhs Sc) rhoi (ELet x rhs' U1) m”),
("chain_let_path", “!sealed D.
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   !g0 G X Y Y' rT rho0 k w m Pt g rho0i rhoi x opb y Sc U1 b ops.
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g rho0i rhoi ==>
   ~buriKLParse$bound g0 x ==> ~text_eqb x G ==> MEM y g ==> MEM b g0 ==>
   (!vy. buriKLValue$lookup y rhoi = SOME vy ==>
      ?vb. buriKLValue$lookup b rhoi = SOME vb /\ pops vb ops = SOME vy) ==>
   (!k' w' v0 v. k' <= k ==> buriJitKRef$wext w w' ==>
     chain_hyps sealed D g0 G Y Y' rT rho0 k' w' ((x,b,ops ++ [opb])::fdrop x Pt)
       (x::g) ((x,v0)::rho0i) ((x,v)::rhoi) ==>
     CRel sealed D k' w' X Y rho0 ((x,v0)::rho0i) Sc ((x,v)::rhoi) U1 m) ==>
   CRel sealed D k w X Y rho0 rho0i
     (ELet x (ECall (if opb then hd_name else tl_name) [EVar y]) Sc) rhoi
     (ELet x (ECall (if opb then hd_name else tl_name) [EVar y]) U1) m”),
 ("chain_fact_cases", “!g0 g Pt x e e'.
   chain_fact g g0 Pt x e e' = fdrop x Pt \/
   (?opb y b ops. e = ECall (if opb then hd_name else tl_name) [EVar y] /\
     e' = e /\ MEM y g /\ chain_fact g g0 Pt x e e' = (x,b,ops ++ [opb])::fdrop x Pt /\
     (flookup y Pt = SOME (b,ops) \/ b = y /\ ops = [] /\ MEM y g0))”),
 ("chain_sound", “!sealed D tp.
   MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   buriJitKRef$D_wf sealed D ==> !check. chk_sound sealed D check ==>
   !g0 G X Y Y' rT rho0 cond k w m Pt g rho0i rhoi U.
   chain_hyps sealed D g0 G Y Y' rT rho0 k w Pt g rho0i rhoi ==>
   chain_chk check g0 Pt G X g cond U ==> CRel sealed D k w X Y rho0 rho0i cond rhoi U m”),
 ("share_rule_sound", “!sealed D tp.
   MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   buriJitKRef$D_wf sealed D ==> rule_sound sealed D share_rule”),
 ("share_rules_sound", “!sealed D tp.
   MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   buriJitKRef$D_wf sealed D ==> EVERY (rule_sound sealed D) share_rules”),
 ("check_share_sound", “!sealed D tp.
   MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
   MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
   buriJitKRef$D_wf sealed D ==> !ps b0 b. check_share ps b0 b ==> KRef sealed D ps b0 b”),
 ("judge_share_sound", “!form witness f. judge_share form witness = SAccepted f ==>
   ?ps b0 b. buriKLParse$parse [] (buriJitLowerStage0$to_value form) = SOME (EDefun f ps b0) /\
   buriKLParse$parse [] (buriJitLowerStage0$to_value witness) = SOME (EDefun f ps b) /\
   (!sealed D tp. MEM (thaw_name,FUser [tp] (EApp (EVar tp) [])) D ==>
    MEM (hd_name,FPrim PHd) D /\ MEM (tl_name,FPrim PTl) D ==>
    buriJitKRef$D_wf sealed D ==> KRef sealed D ps b0 b)”),
 ("hp_of_com", “!s m. Com s m ==> buriJitKRef$StoreHas D_hp s”),
 ("lit_vrel", “!sealed D e v k w. lit_val e = SOME v ==> buriJitKRef$VRel sealed D k w v v”),
 ("lit_kref", “!sealed D g e v. lit_val e = SOME v ==> KRef sealed D g e e”),
 ("cx_accepted", “share_rule cx_rec [] cx_src cx_tgt”),
 ("cx_inv_step", “!sealed c l c1. step_r (jit_rules sealed) jit_profile c l c1 ==>
   cx_inv sealed c ==> cx_inv sealed c1”),
("cx_inv_star", ``!sealed c t c'.
  star (step_r (jit_rules sealed) jit_profile) c t c' ==>
  cx_inv sealed c ==> cx_inv sealed c'``),
("cx_runs_tau", ``!sealed n c c1 c2.
  next_r (jit_rules sealed) jit_profile c = MTau c1 ==>
  buriJitKRef$runs sealed n c1 [] c2 ==> buriJitKRef$runs sealed (SUC n) c [] c2``),
("cx_tgt_runs", ``!sealed. buriJitKRef$runs sealed 9
  <|ctl := Eval [] cx_tgt; kont := []; mem := cx_s|> []
  <|ctl := Throw (XUndefinedFun thaw_name); kont := [];
    mem := <|heap := [[]]; gvals := []; gfuns := D_hp|> |>``),
("share_rule_needs_thaw", ``!sealed. ~buriJitFrontCheck$rule_sound sealed D_hp share_rule``),
("share_rule_sound_needs_thaw", ``!sealed.
  (buriJitFrontCheck$FrontHyps sealed D_hp ==> buriJitFrontCheck$rule_sound sealed D_hp share_rule) ==>
  ~buriJitFrontCheck$FrontHyps sealed D_hp``),
("hd_tl_differ", ``hd_name <> tl_name``),
("share_needs_thaw_outright", ``!sealed. MEM hd_name sealed ==> MEM tl_name sealed ==>
  buriJitKRef$D_wf sealed D_hp /\
  buriJitFrontCheck$FrontHyps sealed D_hp /\
  (MEM (hd_name,FPrim PHd) D_hp /\ MEM (tl_name,FPrim PTl) D_hp) /\
  ~buriJitFrontCheck$rule_sound sealed D_hp share_rule``),
("thaw_fixed", ``is_fixed_name thaw_name = T``),
("thaw_defun_refused", ``!sealed rho ps b k s.
   eval_move_r (jit_rules sealed) jit_profile rho (EDefun thaw_name ps b) k s =
   MTau <| ctl := Throw XBadDefinition; kont := k; mem := s |>``),
 ("fixed_step", ``!sealed c l c' f.
   step_r (jit_rules sealed) jit_profile c l c' ==> is_fixed_name f = T ==>
   buriKLValue$lookup f c'.mem.gfuns = buriKLValue$lookup f c.mem.gfuns``),
 ("thaw_stable", ``!sealed c t c'. buriJitKRef$srun sealed c t c' ==>
   buriKLValue$lookup thaw_name c'.mem.gfuns = buriKLValue$lookup thaw_name c.mem.gfuns``),
 ("hd_tl_fixed", ``is_fixed_name hd_name = T /\ is_fixed_name tl_name = T``),
 ("hd_tl_defun_refused", ``!sealed rho ps b k s.
   eval_move_r (jit_rules sealed) jit_profile rho (EDefun hd_name ps b) k s =
   MTau <| ctl := Throw XBadDefinition; kont := k; mem := s |> /\
   eval_move_r (jit_rules sealed) jit_profile rho (EDefun tl_name ps b) k s =
   MTau <| ctl := Throw XBadDefinition; kont := k; mem := s |>``),
 ("hd_tl_stable", ``!sealed c t c'. buriJitKRef$srun sealed c t c' ==>
   buriKLValue$lookup hd_name c'.mem.gfuns = buriKLValue$lookup hd_name c.mem.gfuns /\
   buriKLValue$lookup tl_name c'.mem.gfuns = buriKLValue$lookup tl_name c.mem.gfuns``),
 ("comp_no_app_slot", ``!c g top h l d r r'.
   ~buriJitLowerRel$Comp c g top (EApp h l) (DSlot d) r r'``),
 ("comp_no_app", ``!c g top h l dst r r'.
   ~buriJitLowerRel$Comp c g top (EApp h l) dst r r'``),
 ("ht_not_com", ``!D tp s m. MEM (thaw_name,kernel_thaw tp) D ==>
   buriJitKRef$StoreHas D s ==> ~buriJitLowerStep$Com s m``),
 ("ht_not_compiled", ``!D tp cs. MEM (thaw_name,kernel_thaw tp) D ==>
   buriJitKRef$D_compiled D cs = F``),
 ("ht_dwf_sat", ``!tp. buriJitKRef$D_wf [thaw_name] [(thaw_name,kernel_thaw tp)] /\
   MEM (thaw_name,kernel_thaw tp) [(thaw_name,kernel_thaw tp)]``),
 ("hx_accepted", ``!flag. share_rule hx_rec [hx_V] (hx_src flag) (hx_tgt flag) = T``),
("reach_head", ``!n c l. reach n c = SOME l ==> MEM c l``),
("reach_closed", ``!n c l. reach n c = SOME l ==>
 !x x1. MEM x l ==> next_r (jit_rules share_sealed) jit_profile x = MTau x1 ==> MEM x1 l``),
("hx_inv_step", ``!n c0 l. reach n c0 = SOME l ==>
 EVERY (\c. case next_r (jit_rules share_sealed) jit_profile c of MIO _ _ => F | _ => T) l ==>
 EVERY (\c. EVERY buriJitKRefBase$nontrap c.kont) l ==>
 !c lb c1. step_r (jit_rules share_sealed) jit_profile c lb c1 ==> hx_inv l c ==> hx_inv l c1``),
("hx_inv_star", ``!n c0 l. reach n c0 = SOME l ==>
 EVERY (\c. case next_r (jit_rules share_sealed) jit_profile c of MIO _ _ => F | _ => T) l ==>
 EVERY (\c. EVERY buriJitKRefBase$nontrap c.kont) l ==>
 !c t c'. star (step_r (jit_rules share_sealed) jit_profile) c t c' ==> hx_inv l c ==> hx_inv l c'``),
("hx_src_reach", ``!flag. ?l.
 reach 60 <|ctl := Eval hx_rho (hx_src flag); kont := []; mem := hx_s flag|> = SOME l /\
 EVERY (\c. case next_r (jit_rules share_sealed) jit_profile c of MIO _ _ => F | _ => T) l /\
 EVERY (\c. EVERY buriJitKRefBase$nontrap c.kont) l /\ EVERY ret_one l``),
("hx_tgt_runs", ``!flag. ?s'. buriJitKRef$runs share_sealed 25
 <|ctl := Eval hx_rho (hx_tgt flag); kont := []; mem := hx_s flag|> []
 <|ctl := Ret (buriKLValue$VNum (NInt 0)); kont := []; mem := s'|>``),
("thaw_hd_differ", ``thaw_name <> hd_name``),
("thaw_tl_differ", ``thaw_name <> tl_name``),
("share_needs_hd_tl", ``!flag.
 buriJitKRef$D_wf share_sealed (hx_D flag) /\ FrontHyps share_sealed (hx_D flag) /\
 MEM (thaw_name, kernel_thaw hx_tp) (hx_D flag) /\
 MEM (hx_op (~flag), FPrim (hx_prim (~flag))) (hx_D flag) /\
 ~MEM (hx_op flag, FPrim (hx_prim flag)) (hx_D flag) /\
 ~buriJitFrontCheck$rule_sound share_sealed (hx_D flag) share_rule``),
("share_premises_sat", ``!tp. buriJitKRef$D_wf share_sealed (D_share tp) /\
 MEM (thaw_name, FUser [tp] (EApp (EVar tp) [])) (D_share tp) /\
 (MEM (hd_name, FPrim PHd) (D_share tp) /\ MEM (tl_name, FPrim PTl) (D_share tp))``),
("fresh_not_bound", ``!ns g G. (!x. MEM x g ==> ~buriJitKRef$reserved ns x) ==>
 buriJitKRef$reserved ns G ==> ~buriKLParse$bound g G``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "lookup_other" then 1 else 0)
 then print ("BURI_GOAL JitFrontShare.JitFrontShare." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitFrontShare.JitFrontShare." goals;
val _ = export_theory();
