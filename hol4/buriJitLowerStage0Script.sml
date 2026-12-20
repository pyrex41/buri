open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriKLSyntaxTheory buriKLValueTheory
     buriKLParseTheory buriJitMachineTheory buriJitLoaderTheory
     buriJitLowerRelTheory buriJitLowerCheckTheory;
val _ = new_theory "buriJitLowerStage0";

(* rocq/JitLowerStage0.v. The tokenizer remains trusted (OB-JIT-LOWER-READER). *)
Datatype:
 sx = XSym string | XInt int | XReal num | XStr (num list) | XList (sx list)
End

(* Spell out each right fold by structural recursion on the list. *)
Definition to_value_def:
 (to_value (XSym s) =
   if s = "true" then buriKLValue$VBool T else
   if s = "false" then buriKLValue$VBool F else buriKLValue$VSym (of_string s)) /\
 (to_value (XInt z) = VNum (NInt z)) /\
 (to_value (XReal b) = VNum (NFloat b)) /\
 (to_value (XStr txt) = buriKLValue$VStr txt) /\
 (to_value (XList xs) = to_value_list xs) /\
 (to_value_list [] = buriKLValue$VNil) /\
 (to_value_list (x::xs) = VCons (to_value x) (to_value_list xs))
End

Definition to_val_def:
 (to_val (XSym s) =
   if s = "true" then buriJitMachine$VBool T else
   if s = "false" then buriJitMachine$VBool F else
   buriJitMachine$VSym (buriJitMachine$sym s)) /\
 (to_val (XInt z) = VFix z) /\
 (to_val (XReal b) = VReal b) /\
 (to_val (XStr txt) = buriJitMachine$VStr (MAP binary_of_num txt)) /\
 (to_val (XList xs) = to_val_list xs) /\
 (to_val_list [] = buriJitMachine$VNil) /\
 (to_val_list (x::xs) = VPair (to_val x) (to_val_list xs))
End

Datatype:
 verdict = Accepted (num list) | Rejected (num list) | Unparsed
End

Definition judge_def:
 judge form sbc =
   case (parse [] (to_value form), to_val sbc) of
     (SOME (EDefun f ps b),
      VPair (buriJitMachine$VSym _)
        (VPair (buriJitMachine$VSym g) (VPair code buriJitMachine$VNil))) =>
       if lower_sym f <> g then Unparsed else
       (case build_code prim_tree 64 code of
          LOk c =>
            if code_arity c = LENGTH ps /\ code_entry c = NONE /\ check_fn c ps b
            then Accepted f else Rejected f
        | LErr _ => Rejected f)
   | _ => Unparsed
End

Definition judge_all_def:
 (judge_all (f::fs) (s::ss) = judge f s :: judge_all fs ss) /\
 (judge_all [] [] = []) /\
 (judge_all _ _ = [Unparsed])
End

Definition tally_def:
 tally fs ss =
   FOLDR (\v (((a,r),u),names).
     case v of
       Accepted f => (((SUC a,r),u),f::names)
     | Rejected _ => (((a,SUC r),u),names)
     | Unparsed => (((a,r),SUC u),names))
     (((0,0),0),[]) (judge_all fs ss)
End

val _ = export_theory ();
