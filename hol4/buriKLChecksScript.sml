open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory intLib
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory buriKLControlTheory;
val _ = new_theory "buriKLChecks";

(* Finite regression probes only. Never save these as migrated theorems. *)
fun check (label,tm) =
  let val result = rhs (concl (EVAL tm))
  in if aconv result T then print ("KL_CHECK " ^ label ^ "\n")
     else (print_term result; raise Fail label) end;
val probes = [
 ("codepoint",``rule_n_to_string [VNum (NInt 65)] s = ret (VStr [65]) s``),
 ("surrogate",``rule_n_to_string [VNum (NInt 55296)] s = dom PNToString``),
 ("negative_size",``rule_absvector P [VNum (NInt (-1))] s = dom PAbsvector``),
 ("bad_arity",``rule_eval_kl [] s = dom PEvalKL``),
 ("wrong_type",``rule_address_set [VBool T] s = dom PAddressSet``),
 ("bound",``parse [[1]] (VSym [1]) = SOME (EVar [1])``),
 ("unbound",``parse [] (VSym [1]) = SOME (ESym [1])``),
 ("lambda",``parse [] (VCons (VSym (kw "lambda"))
    (VCons (VSym [1]) (VCons (VSym [1]) VNil))) = SOME (ELam [1] (EVar [1]))``),
 ("malformed_keyword",``parse [] (VCons (VSym (kw "if")) VNil) = NONE``),
 ("improper",``parse [] (VCons (VSym [1]) (VBool T)) = NONE``),
 ("dynamic",``parse [[1]] (VCons (VSym [1]) VNil) = SOME (EApp (EVar [1]) [])``),
 ("named",``parse [] (VCons (VSym [1]) VNil) = SOME (ECall [1] [])``),
 ("defun_scope",``parse [[1]] (VCons (VSym (kw "defun"))
   (VCons (VSym [2]) (VCons VNil (VCons (VSym [1]) VNil)))) =
   SOME (EDefun [2] [] (ESym [1]))``),
 ("computed_head",``parse [] (VCons (VBool T) VNil) = SOME (EApp (EBool T) [])``),
 ("thaw",``apply_value P (VFrozen ENil []) [] [] s =
    MTau <|ctl := Eval [] ENil; kont := []; mem := s|>``),
 ("thaw_arity",``apply_value P (VFrozen ENil []) [VNil] [] s =
    MTau <|ctl := Throw XArity; kont := []; mem := s|>``),
 ("unwind",``throw_move XArity (KTrap ENil []) [] s =
    MTau <|ctl := Eval [] ENil; kont := [KApply [VExn XArity]]; mem := s|>``),
 ("left_first",``eval_move P [] (EApp ENil [EBool T]) [] s =
    MTau (push P (KHead [EBool T] []) [] (Eval [] ENil) s)``)
];
val _ = List.app check probes;
val _ = export_theory();
