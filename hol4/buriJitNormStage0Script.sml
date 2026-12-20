open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriJitMachineTheory buriJitLoaderTheory buriJitLowerRelTheory
     buriJitLowerCheckTheory buriJitLowerStage0Theory buriJitNormTheory;
val _ = new_theory "buriJitNormStage0";

(* rocq/JitNormStage0.v. Acceptance concerns emission from an erased witness. *)
Definition decode_def:
 (decode (XList (XSym h::rest)) =
   if h = "const" then (case rest of [v] => SOME (NConst (to_value v)) | _ => NONE)
   else if h = "var" then (case rest of [XSym y] => SOME (NVar (of_string y)) | _ => NONE)
   else if h = "if" then
     (case rest of [c;a;b] => (case (decode c,decode a,decode b) of
       (SOME u,SOME v,SOME w) => SOME (NIf u v w) | _ => NONE) | _ => NONE)
   else if h = "and" then
     (case rest of [a;b] => (case (decode a,decode b) of
       (SOME u,SOME v) => SOME (NAnd u v) | _ => NONE) | _ => NONE)
   else if h = "or" then
     (case rest of [a;b] => (case (decode a,decode b) of
       (SOME u,SOME v) => SOME (NOr u v) | _ => NONE) | _ => NONE)
   else if h = "let" then
     (case rest of [XSym y;a;b] => (case (decode a,decode b) of
       (SOME u,SOME v) => SOME (NLet (of_string y) u v) | _ => NONE) | _ => NONE)
   else if h = "do" then
     (case rest of [a;b] => (case (decode a,decode b) of
       (SOME u,SOME v) => SOME (NDo u v) | _ => NONE) | _ => NONE)
   else if h = "lambda" then
     (case rest of [XSym y;b] => OPTION_MAP (NLambda (of_string y)) (decode b) | _ => NONE)
   else if h = "freeze" then
     (case rest of [b] => OPTION_MAP NFreeze (decode b) | _ => NONE)
   else if h = "prim" then
     (case rest of [XSym y;XList l] => OPTION_MAP (NPrim (of_string y)) (decode_args l) | _ => NONE)
   else if h = "call" then
     (case rest of [XSym y;XList l] => OPTION_MAP (NCall (of_string y)) (decode_args l) | _ => NONE)
   else if h = "apply" then
     (case rest of [f] => OPTION_MAP NApply0 (decode f)
       | [f;a] => (case (decode f,decode a) of
          (SOME u,SOME v) => SOME (NApply1 u v) | _ => NONE) | _ => NONE)
   else if h = "trap" then
     (case rest of [b;XSym y;hd] => (case (decode b,decode hd) of
       (SOME u,SOME v) => SOME (NTrap u (of_string y) v) | _ => NONE) | _ => NONE)
   else NONE) /\
 (decode _ = NONE) /\
 (decode_args [] = SOME []) /\
 (decode_args (a::l) = case (decode a,decode_args l) of
   (SOME n,SOME ns) => SOME (n::ns) | _ => NONE)
Termination
 WF_REL_TAC `measure (\z. case z of INL x => sx_size x | INR xs => sx1_size xs)` >>
 rpt strip_tac >> gvs [sx_size_def] >> decide_tac
End

Definition syms_def:
 (syms [] = SOME []) /\
 (syms (XSym s::l) = OPTION_MAP (CONS (of_string s)) (syms l)) /\
 (syms _ = NONE)
End

Definition decode_entry_def:
 decode_entry x = case x of
   XList [XSym f;XList ps;n] => (case (syms ps,decode n) of
     (SOME params,SOME body) => SOME ((of_string f,params),body) | _ => NONE)
 | _ => NONE
End

Definition names_eqb_def:
 (names_eqb [] [] = T) /\
 (names_eqb (x::a) (y::b) = (text_eqb x y /\ names_eqb a b)) /\
 (names_eqb _ _ = F)
End

Datatype:
 front_end = FrontEndUnchecked
End
Datatype:
 core = CAccepted (num list) (num list list) num
      | CRejected (num list) | CEraseFailed (num list) | CUnparsed
End

Definition judge_core_def:
 judge_core form norm sbc =
   case (parse [] (to_value form),to_val sbc) of
     (SOME (EDefun f ps b),VPair (buriJitMachine$VSym _)
       (VPair (buriJitMachine$VSym g) (VPair code buriJitMachine$VNil))) =>
       if lower_sym f <> g then CUnparsed else
       (case decode_entry norm of
          NONE => CUnparsed
        | SOME ((f',ps'),n) =>
          if ~(text_eqb f f' /\ names_eqb ps ps') then CUnparsed else
          (case erase ps n of
             NONE => CEraseFailed f
           | SOME e =>
             (case build_code prim_tree 64 code of
                LOk c =>
                  if code_arity c = LENGTH ps /\ code_entry c = NONE /\ check_fn c ps e
                  then CAccepted f (port_prims n) (folded n)
                  else CRejected f
              | LErr _ => CRejected f)))
   | _ => CUnparsed
End

Datatype:
 nverdict = NAccepted (num list) (num list list) num bool front_end
          | NRejected (num list) bool | NEraseFailed (num list) | NUnparsed
End

Definition judge_norm_def:
 judge_norm form norm sbc =
   let src = (case judge form sbc of Accepted _ => T | _ => F) in
   case judge_core form norm sbc of
     CAccepted f ports folds => NAccepted f ports folds src FrontEndUnchecked
   | CRejected f => NRejected f src
   | CEraseFailed f => NEraseFailed f
   | CUnparsed => NUnparsed
End

Definition judge_norm_all_def:
 (judge_norm_all (f::fs) (n::ns) (s::ss) = judge_norm f n s :: judge_norm_all fs ns ss) /\
 (judge_norm_all [] [] [] = []) /\
 (judge_norm_all _ _ _ = [NUnparsed])
End

Definition show_def:
 show t = FOLDR (\c s. CHR (c MOD 256)::s) "" t
End
Definition add_new_def:
 (add_new (x:string) [] = [x]) /\
 (add_new x (y::l) = if x = y then y::l else y::add_new x l)
End

Datatype:
 ntally = NTally num num num num num num num num (string list) (string list) (string list)
End
Definition accepted_def:
 accepted (NTally v _ _ _ _ _ _ _ _ _ _) = v
End
Definition rejected_def:
 rejected (NTally _ v _ _ _ _ _ _ _ _ _) = v
End
Definition erase_failed_def:
 erase_failed (NTally _ _ v _ _ _ _ _ _ _ _) = v
End
Definition unparsed_def:
 unparsed (NTally _ _ _ v _ _ _ _ _ _ _) = v
End
Definition front_end_unchecked_def:
 front_end_unchecked (NTally _ _ _ _ v _ _ _ _ _ _) = v
End
Definition with_port_prims_def:
 with_port_prims (NTally _ _ _ _ _ v _ _ _ _ _) = v
End
Definition with_folds_def:
 with_folds (NTally _ _ _ _ _ _ v _ _ _ _) = v
End
Definition src_accepted_def:
 src_accepted (NTally _ _ _ _ _ _ _ v _ _ _) = v
End
Definition lost_def:
 lost (NTally _ _ _ _ _ _ _ _ v _ _) = v
End
Definition gained_def:
 gained (NTally _ _ _ _ _ _ _ _ _ v _) = v
End
Definition port_prims_used_def:
 port_prims_used (NTally _ _ _ _ _ _ _ _ _ _ v) = v
End

Definition tally_step_def:
 tally_step v (NTally a r x u fe wp wf sa lo ga pu) =
   case v of
     NAccepted f ports folds src _ =>
       NTally (SUC a) r x u (SUC fe) (if ports = [] then wp else SUC wp)
         (if folds = 0 then wf else SUC wf) (if src then SUC sa else sa)
         lo (if src then ga else show f::ga) (FOLDR add_new pu (MAP show ports))
   | NRejected f src =>
       NTally a (SUC r) x u fe wp wf (if src then SUC sa else sa)
         (if src then show f::lo else lo) ga pu
   | NEraseFailed _ => NTally a r (SUC x) u fe wp wf sa lo ga pu
   | NUnparsed => NTally a r x (SUC u) fe wp wf sa lo ga pu
End

Definition tally_norm_def:
 tally_norm fs ns ss =
   FOLDR tally_step (NTally 0 0 0 0 0 0 0 0 [] [] []) (judge_norm_all fs ns ss)
End

val goals = [
 ("names_eqb_eq", ``!a b. names_eqb a b = T ==> a = b``),
 ("judge_core_sound", ``!form norm sbc f ports folds.
   judge_core form norm sbc = CAccepted f ports folds ==>
   ?ps b n e code c h.
     parse [] (to_value form) = SOME (EDefun f ps b) /\
     to_val sbc = VPair (buriJitMachine$VSym h)
       (VPair (buriJitMachine$VSym (lower_sym f)) (VPair code buriJitMachine$VNil)) /\
     decode_entry norm = SOME ((f,ps),n) /\
     erase ps n = SOME e /\
     build_code prim_tree 64 code = LOk c /\
     code_arity c = LENGTH ps /\ code_entry c = NONE /\
     CompFn c ps e``),
 ("judge_norm_sound", ``!form norm sbc f ports folds src fe.
   judge_norm form norm sbc = NAccepted f ports folds src fe ==>
   ?ps b n e code c h.
     parse [] (to_value form) = SOME (EDefun f ps b) /\
     to_val sbc = VPair (buriJitMachine$VSym h)
       (VPair (buriJitMachine$VSym (lower_sym f)) (VPair code buriJitMachine$VNil)) /\
     decode_entry norm = SOME ((f,ps),n) /\
     erase ps n = SOME e /\
     build_code prim_tree 64 code = LOk c /\
     code_arity c = LENGTH ps /\ code_entry c = NONE /\
     CompFn c ps e``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitNormStage0.JitNormStage0." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitNormStage0.JitNormStage0." goals;
val _ = export_theory();
