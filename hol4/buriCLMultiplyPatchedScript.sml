open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriPortReaderTheory buriPatchedPrimitiveSourcesTheory buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriCLWrappersTheory buriCLLoweringTheory;
val _ = new_theory "buriCLMultiplyPatched";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["body", "params", "admission_of", "model_h", "bs"];
val _ = List.app (ignore o hide) ["admission_of","model_h"];

Definition patched_multiply_body_def:
 patched_multiply_body = buriCLWrappers$SL [buriCLWrappers$Sy "COND";
 buriCLWrappers$SL [buriCLWrappers$SL [buriCLWrappers$Sy "AND"; buriCLWrappers$fx "X"; buriCLWrappers$fx "Y"]; buriCLWrappers$xy "*"];
 buriCLWrappers$SL [buriCLWrappers$SL [buriCLWrappers$Sy "AND"; buriCLWrappers$df "X"; buriCLWrappers$df "Y"]; buriCLWrappers$SL [buriCLWrappers$Sy "IF"; buriCLWrappers$SL [buriCLWrappers$Sy "OR"; buriCLWrappers$SL [buriCLWrappers$Sy "ZEROP"; buriCLWrappers$Sy "X"]; buriCLWrappers$SL [buriCLWrappers$Sy "ZEROP"; buriCLWrappers$Sy "Y"]]; buriCLLowering$VNum "0"; buriCLWrappers$xy "*"]];
 buriCLWrappers$SL [buriCLWrappers$SL [buriCLWrappers$Sy "AND"; buriCLWrappers$SL [buriCLWrappers$Sy "NUMBERP"; buriCLWrappers$Sy "X"]; buriCLWrappers$SL [buriCLWrappers$Sy "NUMBERP"; buriCLWrappers$Sy "Y"];
         buriCLWrappers$SL [buriCLWrappers$Sy "OR"; buriCLWrappers$SL [buriCLWrappers$Sy "ZEROP"; buriCLWrappers$Sy "X"]; buriCLWrappers$SL [buriCLWrappers$Sy "ZEROP"; buriCLWrappers$Sy "Y"]]]; buriCLLowering$VNum "0"];
 buriCLWrappers$SL [buriCLWrappers$Sy "T"; buriCLWrappers$SL [buriCLWrappers$Sy "*"; buriCLWrappers$dp "X"; buriCLWrappers$dp "Y"]]]
End

Definition admission_of_def:
 admission_of src =
   case buriPortReader$read T src of
     SOME [d] =>
       (case buriCLWrappers$defun_of d of
          SOME ("shen-cl.multiply",(["X";"Y"],[b])) =>
            if buriCLLowering$sv_eqb b patched_multiply_body then SOME b else NONE
        | _ => NONE)
   | _ => NONE
End

Definition sbcl_nonnumber_ops_def:
 sbcl_nonnumber_ops h <=>
   (!v. buriCLWrappers$cdata v ==> h "NUMBERP" [v] = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLWrappers$is_num v))) /\
   (!v. buriCLWrappers$cdata v ==> buriCLWrappers$is_num v = F ==> h "TYPEP" [v;buriCLLowering$VSym "FIXNUM"] = buriCLWrappers$CRet buriCLLowering$VNil) /\
   (!v. buriCLWrappers$cdata v ==> buriCLWrappers$is_num v = F ==> h "TYPEP" [v;buriCLLowering$VSym "DOUBLE-FLOAT"] = buriCLWrappers$CRet buriCLLowering$VNil) /\
   (!v. buriCLWrappers$cdata v ==> buriCLWrappers$is_num v = F ==>
      h "TYPEP" [v;buriCLWrappers$SL [buriCLWrappers$Sy "OR";buriCLWrappers$Sy "INTEGER";buriCLWrappers$Sy "DOUBLE-FLOAT"]] = buriCLWrappers$CRet buriCLLowering$VNil) /\
   (!v. buriCLWrappers$cdata v ==> buriCLWrappers$is_num v = F ==> ?e. h "COERCE" [v;buriCLLowering$VSym "DOUBLE-FLOAT"] = buriCLWrappers$CRaise e)
End

Definition model_h_def:
 model_h f vs =
   if f = "NUMBERP" then
     (case vs of [v] => buriCLWrappers$CRet (buriCLWrappers$hb (buriCLWrappers$is_num v)) | _ => buriCLWrappers$CUnsup)
   else if f = "COERCE" then
     (case vs of
        [buriCLLowering$VNum "1.0";buriCLLowering$VSym "DOUBLE-FLOAT"] => buriCLWrappers$CRet (buriCLLowering$VObj 1)
      | [v;buriCLLowering$VSym "DOUBLE-FLOAT"] => if buriCLWrappers$is_num v then buriCLWrappers$CUnsup else buriCLWrappers$CRaise (buriCLLowering$VObj 4)
      | _ => buriCLWrappers$CUnsup)
   else if f = "TYPEP" then
     (case vs of
        [v;t] => if buriCLWrappers$is_num v then buriCLWrappers$model_arith f vs else
          (case t of
             buriCLLowering$VSym "FIXNUM" => buriCLWrappers$CRet buriCLLowering$VNil
           | buriCLLowering$VSym "DOUBLE-FLOAT" => buriCLWrappers$CRet buriCLLowering$VNil
           | _ => if buriCLLowering$sv_eqb t (buriCLWrappers$SL [buriCLWrappers$Sy "OR";buriCLWrappers$Sy "INTEGER";buriCLWrappers$Sy "DOUBLE-FLOAT"])
                  then buriCLWrappers$CRet buriCLLowering$VNil else buriCLWrappers$CUnsup)
      | _ => buriCLWrappers$CUnsup)
   else buriCLWrappers$model_arith f vs
End

val goals = [
("patched_multiply_admitted", ``admission_of patched_multiply_source = SOME patched_multiply_body``),
 ("patched_differs_from_stock", ``buriCLLowering$sv_eqb patched_multiply_body multiply_body = F``),
 ("raise_first", ``!h m env g x y e. plain g = T ==>
   ceval m h env x = CRaise e ==> ceval (SUC m) h env (SL [Sy g;x;y]) = CRaise e``),
 ("raise_second", ``!h m env g x y v e. plain g = T ==>
   ceval m h env x = CRet v ==> ceval m h env y = CRaise e ==>
   ceval (SUC m) h env (SL [Sy g;x;y]) = CRaise e``),
 ("dp_raise", ``!h. sbcl_nonnumber_ops h ==> !m env x v.
   cdata v ==> is_num v = F ==> ceval (SUC (SUC (SUC m))) h env x = CRet v ==>
   ?e. ceval (SUC (SUC (SUC (SUC m)))) h env (SL [Sy "shen-cl.double-precision";x]) = CRaise e``),
 ("and3_nil", ``!h m env x y z. ceval m h env x = CRet buriCLLowering$VNil ==>
   ceval (SUC m) h env (SL [Sy "AND";x;y;z]) = CRet buriCLLowering$VNil``),
 ("and3_t", ``!h m env x y z v. ceval m h env x = CRet v ==> buriCLWrappers$truthy v = T ==>
   ceval (SUC m) h env (SL [Sy "AND";x;y;z]) = ceval (SUC m) h env (SL [Sy "AND";y;z])``),
 ("patched_multiply_int", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==> sbcl_nonnumber_ops h ==>
   !x y n. n >= 10 ==> ceval n h (env2 (zs x) (zs y)) patched_multiply_body = CRet (zs (x * y))``),
 ("patched_multiply_rejects_nonnumber", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==> sbcl_nonnumber_ops h ==>
   !a b n. cdata a ==> cdata b ==> (is_num a = F \/ is_num b = F) ==> n >= 10 ==>
   ?e. ceval n h (env2 a b) patched_multiply_body = CRaise e``),
 ("profile_multiply_nonnumber", ``!Pr st t z.
   buriKLPrimitives$rule_arith Pr PMul (λa b. a * b)
     [buriKLValue$VNum (NInt z);buriKLValue$VSym t] st = buriKLPrimitives$dom PMul /\
   buriKLPrimitives$rule_arith Pr PMul (λa b. a * b)
     [buriKLValue$VSym t;buriKLValue$VNum (NInt z)] st = buriKLPrimitives$dom PMul``),
 ("model_satisfiable", ``sbcl_arith_ops model_h mratio mdouble
   (buriCLLowering$VObj 1) (buriCLLowering$VObj 3) /\ sbcl_nonnumber_ops model_h``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL CLMultiplyPatched.CLMultiplyPatched." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CLMultiplyPatched.CLMultiplyPatched." goals;
val _ = export_theory();
