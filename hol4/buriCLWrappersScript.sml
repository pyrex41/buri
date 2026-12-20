open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriCLLoweringTheory buriPortReaderTheory buriPrimitiveSourcesTheory buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriNativeTheory;
val _ = new_theory "buriCLWrappers";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["body","params","bs","assoc","is_num","is_cons","is_str","truthy","plain","special","x","P","program","admission","data","is_text","is_pair","bound","model_op","admission_of","rho1","rho2","SL","Sy","datum","yield","op"];
val _ = type_abbrev ("cdef", ``:string list # sv list``);
Definition params_of_def:
 params_of v =
   case buriPortReader$to_list v of
     SOME xs => FOLDR (λx acc. case (x,acc) of
        (buriCLLowering$VSym s,SOME r) => SOME (s::r) | _ => NONE) (SOME []) xs
   | NONE => NONE
End
Definition defun_of_def:
 defun_of d =
   case buriPortReader$to_list d of
     SOME (buriCLLowering$VSym "DEFUN"::buriCLLowering$VSym f::ps::body) =>
       OPTION_MAP (λnames. (f,(names,body))) (params_of ps)
   | _ => NONE
End
Definition SL_def:
 SL = FOLDR buriCLLowering$VCons buriCLLowering$VNil
End
Definition Sy_def:
 Sy = buriCLLowering$VSym
End
Definition Q_def:
 Q x = SL [Sy "QUOTE"; x]
End
Definition bool_body_def:
 bool_body g args = SL [Sy "IF"; SL (Sy g :: MAP Sy args); Q (Sy "true"); Q (Sy "false")]
End
Definition fx_def:
 fx v = SL [Sy "TYPEP"; Sy v; Q (Sy "FIXNUM")]
End
Definition df_def:
 df v = SL [Sy "TYPEP"; Sy v; Q (Sy "DOUBLE-FLOAT")]
End
Definition dp_def:
 dp v = SL [Sy "shen-cl.double-precision"; Sy v]
End
Definition absequal_body_def:
 absequal_body = SL [Sy "COND";
 SL [SL [Sy "EQ"; Sy "X"; Sy "Y"]; Sy "T"];
 SL [fx "X"; SL [Sy "IF"; fx "Y"; SL [Sy "EQL"; Sy "X"; Sy "Y"];
                 SL [Sy "AND"; SL [Sy "NUMBERP"; Sy "Y"]; SL [Sy "="; Sy "X"; Sy "Y"]]]];
 SL [SL [Sy "NUMBERP"; Sy "X"]; SL [Sy "AND"; SL [Sy "NUMBERP"; Sy "Y"]; SL [Sy "="; Sy "X"; Sy "Y"]]];
 SL [SL [Sy "CONSP"; Sy "X"]; SL [Sy "AND"; SL [Sy "CONSP"; Sy "Y"];
   SL [Sy "shen-cl.absequal"; SL [Sy "CAR"; Sy "X"]; SL [Sy "CAR"; Sy "Y"]];
   SL [Sy "shen-cl.absequal"; SL [Sy "CDR"; Sy "X"]; SL [Sy "CDR"; Sy "Y"]]]];
 SL [SL [Sy "STRINGP"; Sy "X"]; SL [Sy "AND"; SL [Sy "STRINGP"; Sy "Y"]; SL [Sy "STRING="; Sy "X"; Sy "Y"]]];
 SL [SL [Sy "ARRAYP"; Sy "X"]; SL [Sy "AND"; SL [Sy "ARRAYP"; Sy "Y"]; SL [Sy "NOT"; SL [Sy "STRINGP"; Sy "Y"]];
   SL [Sy "CF-VECTORS"; Sy "X"; Sy "Y"; SL [Sy "LENGTH"; Sy "X"]; SL [Sy "LENGTH"; Sy "Y"]]]];
 SL [SL [Sy "SYMBOLP"; Sy "X"]; buriCLLowering$VNil];
 SL [Sy "T"; SL [Sy "EQUAL"; Sy "X"; Sy "Y"]]]
End
Definition numeric_equal_body_def:
 numeric_equal_body = SL [Sy "IF"; SL [Sy "AND"; SL [Sy "INTEGERP"; Sy "X"]; SL [Sy "INTEGERP"; Sy "Y"]];
 SL [Sy "="; Sy "X"; Sy "Y"];
 SL [Sy "AND"; SL [Sy "NUMBERP"; Sy "X"]; SL [Sy "NUMBERP"; Sy "Y"]; SL [Sy "="; Sy "X"; Sy "Y"]]]
End
Definition double_precision_body_def:
 double_precision_body = SL [Sy "IF"; SL [Sy "TYPEP"; Sy "X"; Q (SL [Sy "OR"; Sy "INTEGER"; Sy "DOUBLE-FLOAT"])];
 Sy "X"; SL [Sy "COERCE"; Sy "X"; Q (Sy "DOUBLE-FLOAT")]]
End
Definition xy_def:
 xy g = SL [Sy g; Sy "X"; Sy "Y"]
End
Definition multiply_body_def:
 multiply_body = SL [Sy "COND";
 SL [SL [Sy "AND"; fx "X"; fx "Y"]; xy "*"];
 SL [SL [Sy "AND"; df "X"; df "Y"]; SL [Sy "IF"; SL [Sy "OR"; SL [Sy "ZEROP"; Sy "X"]; SL [Sy "ZEROP"; Sy "Y"]]; buriCLLowering$VNum "0"; xy "*"]];
 SL [SL [Sy "OR"; SL [Sy "ZEROP"; Sy "X"]; SL [Sy "ZEROP"; Sy "Y"]]; buriCLLowering$VNum "0"];
 SL [Sy "T"; SL [Sy "*"; dp "X"; dp "Y"]]]
End
Definition additive_body_def:
 additive_body g = SL [Sy "COND";
 SL [SL [Sy "AND"; fx "X"; fx "Y"]; xy g];
 SL [SL [Sy "AND"; df "X"; df "Y"]; xy g];
 SL [Sy "T"; SL [Sy g; dp "X"; dp "Y"]]]
End
Definition divide_body_def:
 divide_body = SL [Sy "LET"; SL [SL [Sy "DIV"; SL [Sy "/"; dp "X"; dp "Y"]]];
 SL [Sy "IF"; SL [Sy "INTEGERP"; Sy "DIV"]; Sy "DIV";
     SL [Sy "*"; SL [Sy "COERCE"; buriCLLowering$VNum "1.0"; Q (Sy "DOUBLE-FLOAT")]; Sy "DIV"]]]
End
Definition step_body_def:
 step_body g = SL [Sy "IF"; fx "X"; SL [Sy g; SL [Sy "THE"; Sy "FIXNUM"; Sy "X"]]; SL [Sy g; Sy "X"]]
End
Definition expected_program_def:
 expected_program = [
 ("cons?", (["X"], [bool_body "CONSP" ["X"]]));
 ("string?", (["S"], [bool_body "STRINGP" ["S"]]));
 ("number?", (["N"], [bool_body "NUMBERP" ["N"]]));
 ("shen-cl.equal?", (["X"; "Y"], [bool_body "shen-cl.absequal" ["X"; "Y"]]));
 ("shen-cl.absequal", (["X"; "Y"], [absequal_body]));
 ("shen-cl.numeric-equal", (["X"; "Y"], [numeric_equal_body]));
 ("shen-cl.double-precision", (["X"], [double_precision_body]));
 ("shen-cl.multiply", (["X"; "Y"], [multiply_body]));
 ("shen-cl.add", (["X"; "Y"], [additive_body "+"]));
 ("shen-cl.subtract", (["X"; "Y"], [additive_body "-"]));
 ("shen-cl.divide", (["X"; "Y"], [divide_body]));
 ("shen-cl.greater?", (["X"; "Y"], [bool_body ">" ["X"; "Y"]]));
 ("shen-cl.less?", (["X"; "Y"], [bool_body "<" ["X"; "Y"]]));
 ("shen-cl.greater-than-or-equal-to?", (["X"; "Y"], [bool_body ">=" ["X"; "Y"]]));
 ("shen-cl.less-than-or-equal-to?", (["X"; "Y"], [bool_body "<=" ["X"; "Y"]]));
 ("shen-cl.increment", (["X"], [step_body "1+"]));
 ("shen-cl.decrement", (["X"], [step_body "1-"]))]
End
Definition decode_all_def:
 (decode_all [] = SOME []) /\
 (decode_all (d::ds) =
    case (defun_of d,decode_all ds) of
      (SOME x,SOME r) => SOME (x::r) | _ => NONE)
End
Definition lbeq_def:
 (lbeq (f:'a -> 'a -> bool) [] [] = T) /\
 (lbeq f (x::xs) (y::ys) = (f x y /\ lbeq f xs ys)) /\
 (lbeq f _ _ = F)
End
Definition cdef_eqb_def:
 cdef_eqb (a:string # cdef) (b:string # cdef) =
   ((FST a = FST b /\ lbeq (λx y. x = y) (FST (SND a)) (FST (SND b))) /\
    lbeq buriCLLowering$sv_eqb (SND (SND a)) (SND (SND b)))
End
Definition admission_of_def:
 admission_of src =
   case buriPortReader$read T src of
     SOME (a::b::c::d::e::f::cf::rest) =>
       (case (defun_of cf,decode_all (a::b::c::d::e::f::rest)) of
          (SOME ("CF-VECTORS",(["X";"Y";"LX";"LY"],_)),SOME ds) =>
            if lbeq cdef_eqb ds expected_program then SOME ds else NONE
        | _ => NONE)
   | _ => NONE
End
Definition admission_def:
 admission = admission_of buriPrimitiveSources$cl_source
End
Definition program_def:
 program = expected_program
End
Definition assoc_def:
 (assoc (f:string) ([]:(string # cdef) list) = NONE) /\
 (assoc f ((g,d)::r) = if f = g then SOME d else assoc f r)
End
Definition boolean_wrappers_def:
 boolean_wrappers = ["cons?"; "string?"; "number?"; "shen-cl.equal?"; "shen-cl.greater?";
 "shen-cl.less?"; "shen-cl.greater-than-or-equal-to?"; "shen-cl.less-than-or-equal-to?"]
End
Definition is_wrapper_def:
 is_wrapper f = EXISTS (λg. f = g) boolean_wrappers
End
Definition wrapped_def:
 wrapped hp other f vs (s:'a) (res:'a out) =
   case (is_wrapper f,assoc f program) of
     (T,SOME (ps,[b])) => LENGTH ps = LENGTH vs /\
       buriCLLowering$ev hp other (ZIP (ps,vs)) b s res
   | _ => hp f vs s res
End

Datatype:
 cres = CRet sv | CRaise sv | CFuel | CUnsup
End

Definition host_true_def:
 host_true = buriCLLowering$VSym "T"
End

Definition hb_def:
 hb b = if b then host_true else buriCLLowering$VNil
End

Definition truthy_def:
 truthy v = (case v of buriCLLowering$VNil => F | _ => T)
End

Definition special_def:
 special h = MEM h ["DECLARE";"LOOP";"THE";"FUNCTION";"SETQ";"SETF";"LAMBDA";
                    "DEFUN";"LET*";"PROGN";"BLOCK";"RETURN";"TAGBODY";"GO"]
End

Definition ceval_args_def:
 (ceval_args (run1:sv -> cres) [] = INL []) /\
 (ceval_args run1 (x::r) =
    case run1 x of
      CRet v => (case ceval_args run1 r of INL vs => INL (v::vs) | INR err => INR err)
    | err => INR err)
End

Definition ceval_clauses_def:
 (ceval_clauses run1 [] = CRet buriCLLowering$VNil) /\
 (ceval_clauses run1 (cl::cs) =
    case buriPortReader$to_list cl of
      SOME [t;b] => (case run1 t of
        CRet v => (if truthy v then run1 b else ceval_clauses run1 cs)
      | err => err)
    | _ => CUnsup)
End

Definition ceval_ands_def:
 (ceval_ands (run1:sv -> cres) [] = CRet host_true) /\
 (ceval_ands run1 (x::r) =
    if r = [] then run1 x else
    case run1 x of CRet buriCLLowering$VNil => CRet buriCLLowering$VNil
                 | CRet _ => ceval_ands run1 r
                 | err => err)
End

Definition ceval_ors_def:
 (ceval_ors (run1:sv -> cres) [] = CRet buriCLLowering$VNil) /\
 (ceval_ors run1 (x::r) =
    if r = [] then run1 x else
    case run1 x of CRet buriCLLowering$VNil => ceval_ors run1 r
                 | CRet v => CRet v
                 | err => err)
End

Definition ceval_step_def:
 ceval_step recur h env e =
   let run1 = recur h env in
   case e of
     buriCLLowering$VNil => CRet buriCLLowering$VNil
   | buriCLLowering$VSym x =>
       (if x = "T" then CRet host_true else
        case buriCLLowering$lookup x env of SOME v => CRet v | NONE => CUnsup)
   | buriCLLowering$VStr _ => CRet e
   | buriCLLowering$VNum _ => CRet e
   | buriCLLowering$VObj _ => CRet e
   | buriCLLowering$VCons (buriCLLowering$VSym hd) rest =>
     (case buriPortReader$to_list rest of
        NONE => CUnsup
      | SOME xs =>
        if hd = "QUOTE" then (case xs of [d] => CRet d | _ => CUnsup)
        else if hd = "IF" then
          (case xs of [c;a;b] =>
            (case run1 c of CRet v => (if truthy v then run1 a else run1 b) | err => err)
           | _ => CUnsup)
        else if hd = "COND" then ceval_clauses run1 xs
        else if hd = "AND" then ceval_ands run1 xs
        else if hd = "OR" then ceval_ors run1 xs
        else if hd = "LET" then
          (case xs of [bs;bod] =>
            (case buriPortReader$to_list bs of SOME [b] =>
              (case buriPortReader$to_list b of SOME [buriCLLowering$VSym x;init] =>
                (case run1 init of CRet v => recur h ((x,v)::env) bod | err => err)
               | _ => CUnsup)
             | _ => CUnsup)
           | _ => CUnsup)
        else if hd = "THE" then (case xs of [_;x] => run1 x | _ => CUnsup)
        else if special hd then CUnsup
        else (case ceval_args run1 xs of
                INR err => err
              | INL vs => (case assoc hd program of
                   SOME (ps,[bod]) => (if LENGTH ps = LENGTH vs then recur h (ZIP (ps,vs)) bod else CUnsup)
                 | SOME _ => CUnsup
                 | NONE => h hd vs)))
   | _ => CUnsup
End

Definition ceval_def:
 (ceval 0 = (\h env e. CFuel)) /\
 (ceval (SUC m) = ceval_step (ceval m))
End

Definition plain_def:
 plain g = ~(g = "QUOTE" \/ g = "IF" \/ g = "COND" \/ g = "AND" \/
             g = "OR" \/ g = "LET" \/ g = "THE" \/ special g)
End

Definition zs_def:
 zs z = buriCLLowering$VNum (buriNative$spelling z)
End

Inductive cdata:
 (!s. cdata (buriCLLowering$VSym s)) /\
 (!s. cdata (buriCLLowering$VStr s)) /\
 cdata buriCLLowering$VNil /\
 (!z. cdata (zs z)) /\
 (!a b. cdata a /\ cdata b ==> cdata (buriCLLowering$VCons a b))
End

Definition is_num_def:
 is_num v = (case v of buriCLLowering$VNum _ => T | _ => F)
End
Definition is_cons_def:
 is_cons v = (case v of buriCLLowering$VCons _ _ => T | _ => F)
End
Definition is_str_def:
 is_str v = (case v of buriCLLowering$VStr _ => T | _ => F)
End

Definition sbcl_equality_ops_def:
 sbcl_equality_ops (h:string -> buriCLLowering$sv list -> cres) <=>
   (!a b. cdata a ==> cdata b ==> ?r.
      h "EQ" [a;b] = CRet (hb r) /\
      (r = T ==> a = b) /\
      ((buriCLLowering$symbolic a \/ buriCLLowering$symbolic b) = T ==> a = b ==> r = T)) /\
   (!a. cdata a ==> ?r.
      h "TYPEP" [a;buriCLLowering$VSym "FIXNUM"] = CRet (hb r) /\
      (r = T ==> buriCLWrappers$is_num a = T)) /\
   (!x y. h "EQL" [zs x;zs y] = CRet (hb (x = y))) /\
   (!a. cdata a ==> h "NUMBERP" [a] = CRet (hb (buriCLWrappers$is_num a))) /\
   (!x y. h "=" [zs x;zs y] = CRet (hb (x = y))) /\
   (!a. cdata a ==> h "CONSP" [a] = CRet (hb (buriCLWrappers$is_cons a))) /\
   (!a b. h "CAR" [buriCLLowering$VCons a b] = CRet a) /\
   (!a b. h "CDR" [buriCLLowering$VCons a b] = CRet b) /\
   (!a. cdata a ==> h "STRINGP" [a] = CRet (hb (buriCLWrappers$is_str a))) /\
   (!s t. h "STRING=" [buriCLLowering$VStr s;buriCLLowering$VStr t] = CRet (hb (s = t))) /\
   (!a. cdata a ==> h "ARRAYP" [a] = CRet (hb (buriCLWrappers$is_str a))) /\
   (!a. cdata a ==> buriCLLowering$symbolic a = T ==> h "SYMBOLP" [a] = CRet host_true)
End

Definition cbound_def:
 (cbound (buriCLLowering$VCons a b) = 10 + MAX (cbound a) (cbound b)) /\
 (cbound _ = (10:num))
End

Definition env2_def:
 env2 (a:buriCLLowering$sv) b = [("X",a);("Y",b)]
End

Definition model_h_def:
 model_h f vs =
   case (f,vs) of
     ("EQ",[a;b]) => CRet (hb (buriCLLowering$symbolic a /\ buriCLLowering$sv_eqb a b))
   | ("TYPEP",[a;buriCLLowering$VSym "FIXNUM"]) => CRet (hb (buriCLWrappers$is_num a))
   | ("EQL",[a;b]) => CRet (hb (buriCLLowering$sv_eqb a b))
   | ("NUMBERP",[a]) => CRet (hb (buriCLWrappers$is_num a))
   | ("=",[a;b]) => CRet (hb (buriCLLowering$sv_eqb a b))
   | ("CONSP",[a]) => CRet (hb (buriCLWrappers$is_cons a))
   | ("CAR",[buriCLLowering$VCons a _]) => CRet a
   | ("CDR",[buriCLLowering$VCons _ b]) => CRet b
   | ("STRINGP",[a]) => CRet (hb (buriCLWrappers$is_str a))
   | ("STRING=",[buriCLLowering$VStr s;buriCLLowering$VStr t]) => CRet (hb (s = t))
   | ("ARRAYP",[a]) => CRet (hb (buriCLWrappers$is_str a))
   | ("SYMBOLP",[a]) => CRet (hb (buriCLLowering$symbolic a))
   | _ => CUnsup
End

Definition sbcl_arith_ops_def:
 sbcl_arith_ops h ratio to_double one_d div0 <=>
   (!z. ?r. h "TYPEP" [zs z;buriCLLowering$VSym "FIXNUM"] = CRet (hb r)) /\
   (!z. h "TYPEP" [zs z;buriCLLowering$VSym "DOUBLE-FLOAT"] = CRet buriCLLowering$VNil) /\
   (!z. h "TYPEP" [zs z;SL [Sy "OR";Sy "INTEGER";Sy "DOUBLE-FLOAT"]] = CRet host_true) /\
   (!x y. h "+" [zs x;zs y] = CRet (zs (x + y))) /\
   (!x y. h "-" [zs x;zs y] = CRet (zs (x - y))) /\
   (!x y. h "*" [zs x;zs y] = CRet (zs (x * y))) /\
   (!z. h "ZEROP" [zs z] = CRet (hb (z = 0))) /\
   (!x y. h "/" [zs x;zs y] =
     (if y = 0 then CRaise div0 else if x % y = 0 then CRet (zs (x / y))
      else CRet (ratio x y))) /\
   (!z. h "INTEGERP" [zs z] = CRet host_true) /\
   (!x y. h "INTEGERP" [ratio x y] = CRet buriCLLowering$VNil) /\
   (h "COERCE" [buriCLLowering$VNum "1.0";buriCLLowering$VSym "DOUBLE-FLOAT"] = CRet one_d) /\
   (!x y. h "*" [one_d;ratio x y] = CRet (to_double x y)) /\
   (!s. h "TYPEP" [buriCLLowering$VSym s;buriCLLowering$VSym "FIXNUM"] = CRet buriCLLowering$VNil)
End

(* DecimalString.NilZero.int_of_string requires at least one decimal digit. *)
Definition zinv_digits_def:
 (zinv_digits [] (acc:int) = SOME acc) /\
 (zinv_digits (c::cs) acc =
   if 48 <= ORD c /\ ORD c <= 57 then zinv_digits cs (10 * acc + &(ORD c - 48))
   else NONE)
End
Definition zinv_def:
 zinv s =
   case s of
     [] => NONE
   | #"-"::cs => if cs = [] then NONE else OPTION_MAP (\z. -z) (zinv_digits cs 0)
   | _ => zinv_digits s 0
End
Definition mratio_def:
 mratio (x:int) (y:int) = buriCLLowering$VObj 0
End
Definition mdouble_def:
 mdouble (x:int) (y:int) = buriCLLowering$VObj 2
End
Definition int2_def:
 int2 f vs =
   case vs of
     [buriCLLowering$VNum s;buriCLLowering$VNum t] =>
       (case (zinv s,zinv t) of (SOME x,SOME y) => f x y | _ => CUnsup)
   | _ => CUnsup
End
Definition model_arith_def:
 model_arith f vs =
   if f = "TYPEP" then
     (case vs of
        [buriCLLowering$VNum s;buriCLLowering$VSym "FIXNUM"] => CRet host_true
      | [buriCLLowering$VSym _;buriCLLowering$VSym "FIXNUM"] => CRet buriCLLowering$VNil
      | [buriCLLowering$VNum _;buriCLLowering$VSym "DOUBLE-FLOAT"] => CRet buriCLLowering$VNil
      | [buriCLLowering$VNum _;_] => CRet host_true
      | _ => CUnsup)
   else if f = "+" then int2 (\x y. CRet (zs (x + y))) vs
   else if f = "-" then int2 (\x y. CRet (zs (x - y))) vs
   else if f = "*" then
     (case vs of [buriCLLowering$VObj 1;buriCLLowering$VObj 0] => CRet (buriCLLowering$VObj 2)
               | _ => int2 (\x y. CRet (zs (x * y))) vs)
   else if f = "ZEROP" then
     (case vs of [buriCLLowering$VNum s] => (case zinv s of SOME z => CRet (hb (z = 0)) | NONE => CUnsup)
               | _ => CUnsup)
   else if f = "/" then int2 (\x y. if y = 0 then CRaise (buriCLLowering$VObj 3)
     else if x % y = 0 then CRet (zs (x / y)) else CRet (mratio x y)) vs
   else if f = "INTEGERP" then
     (case vs of [buriCLLowering$VNum _] => CRet host_true | [buriCLLowering$VObj 0] => CRet buriCLLowering$VNil | _ => CUnsup)
   else if f = "COERCE" then
     (case vs of [buriCLLowering$VNum "1.0";buriCLLowering$VSym "DOUBLE-FLOAT"] => CRet (buriCLLowering$VObj 1) | _ => CUnsup)
   else CUnsup
End

val goals = [
("cl_wrappers_admitted", ``admission = SOME expected_program``),
 ("var_pure", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other e x v.
   x <> "T" ==> buriCLLowering$lookup x e = SOME v ==>
   !s res. buriCLLowering$ev hp other e (VSym x) s res <=> res = Ok v s``),
 ("host_call", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other g e xs vs s t.
   is_fn g = T ==> g <> TRUEP ==>
   (!res s'. ev_list hp other e (SL (MAP Sy xs)) s' res <=> res = LOkL vs s') ==>
   (CLT hp other e (VCons (VSym g) (SL (MAP Sy xs))) s t <=>
     ?res. hp g vs s res /\ cl_test res = t)``),
 ("list_vars1", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other x v s' res.
   x <> "T" ==> (ev_list hp other [(x,v)] (SL (MAP Sy [x])) s' res <=> res = LOkL [v] s')``),
 ("list_vars2", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other v w s' res.
   ev_list hp other [("X",v);("Y",w)] (SL (MAP Sy ["X";"Y"])) s' res <=> res = LOkL [v;w] s'``),
 ("wrapper_test", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other f g xs vs.
   buriCLWrappers$assoc f program = SOME (xs,[bool_body g xs]) ==>
   LENGTH xs = LENGTH vs ==> is_fn g = T ==> g <> TRUEP ==>
   is_wrapper f = T ==> is_wrapper g = F ==>
   (!res s'. ev_list hp other (ZIP (xs,vs)) (SL (MAP Sy xs)) s' res <=> res = LOkL vs s') ==>
   args_refine (wrapped hp other) f vs g vs``),
 ("cons_wrapper", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other v.
   args_refine (wrapped hp other) "cons?" [v] "CONSP" [v]``),
 ("string_wrapper", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other v.
   args_refine (wrapped hp other) "string?" [v] "STRINGP" [v]``),
("number_wrapper", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other v.
   buriCLLowering$args_refine (wrapped hp other) "number?" [v] "NUMBERP" [v]``),
 ("equal_wrapper", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other v w.
   buriCLLowering$args_refine (wrapped hp other) buriCLLowering$EQUALP [v;w] "shen-cl.absequal" [v;w]``),
 ("comparison_wrappers", ``!(hp:string -> sv list -> 'a -> 'a out -> bool) other v w.
   buriCLLowering$args_refine (wrapped hp other) "shen-cl.greater?" [v;w] ">" [v;w] /\
   buriCLLowering$args_refine (wrapped hp other) "shen-cl.greater-than-or-equal-to?" [v;w] ">=" [v;w] /\
   buriCLLowering$args_refine (wrapped hp other) "shen-cl.less?" [v;w] "<" [v;w] /\
   buriCLLowering$args_refine (wrapped hp other) "shen-cl.less-than-or-equal-to?" [v;w] "<=" [v;w]``),
 ("to_list_SL", ``!l. buriPortReader$to_list (SL l) = SOME l``),
 ("ce_var", ``!h m env x v. (x = "T") = F ==> buriCLLowering$lookup x env = SOME v ==>
   ceval (SUC m) h env (buriCLLowering$VSym x) = CRet v``),
 ("ce_if", ``!h m env c a b v. ceval m h env c = CRet v ==>
   ceval (SUC m) h env (SL [Sy "IF";c;a;b]) =
   (if truthy v then ceval m h env a else ceval m h env b)``),
 ("ce_cond_hit", ``!h m env t b cs v. ceval m h env t = CRet v ==> truthy v = T ==>
   ceval (SUC m) h env (SL (Sy "COND" :: SL [t;b] :: cs)) = ceval m h env b``),
 ("ce_cond_miss", ``!h m env t b cs. ceval m h env t = CRet buriCLLowering$VNil ==>
   ceval (SUC m) h env (SL (Sy "COND" :: SL [t;b] :: cs)) =
   ceval (SUC m) h env (SL (Sy "COND" :: cs))``),
("ce_and2", ``!h m env x y v. ceval m h env x = CRet v ==>
    ceval (SUC m) h env (SL [Sy "AND";x;y]) =
      (if truthy v then ceval m h env y else CRet buriCLLowering$VNil)``),
 ("ce_and3", ``!h m env x y z v. ceval m h env x = CRet v ==>
    ceval (SUC m) h env (SL [Sy "AND";x;y;z]) =
      (if truthy v then ceval (SUC m) h env (SL [Sy "AND";y;z]) else CRet buriCLLowering$VNil)``),
 ("ce_or2", ``!h m env x y v. ceval m h env x = CRet v ==>
    ceval (SUC m) h env (SL [Sy "OR";x;y]) =
      (if truthy v then CRet v else ceval m h env y)``),
 ("ce_quote", ``!h m env d. ceval (SUC m) h env (Q d) = CRet d``),
 ("plain_split", ``!g. plain g = T ==>
    (g = "QUOTE") = F /\ (g = "IF") = F /\ (g = "COND") = F /\
    (g = "AND") = F /\ (g = "OR") = F /\ (g = "LET") = F /\
    (g = "THE") = F /\ special g = F``),
 ("ce_host1", ``!h m env g x v r. plain g = T ==> assoc g program = NONE ==>
    ceval m h env x = CRet v ==> h g [v] = r ==>
    ceval (SUC m) h env (SL [Sy g;x]) = r``),
 ("ce_host2", ``!h m env g x y v w r. plain g = T ==> assoc g program = NONE ==>
    ceval m h env x = CRet v ==> ceval m h env y = CRet w ==> h g [v;w] = r ==>
    ceval (SUC m) h env (SL [Sy g;x;y]) = r``),
 ("ce_def2", ``!h m env g x y v w ps body. plain g = T ==>
    assoc g program = SOME (ps,[body]) ==> LENGTH ps = 2 ==>
    ceval m h env x = CRet v ==> ceval m h env y = CRet w ==>
    ceval (SUC m) h env (SL [Sy g;x;y]) = ceval m h (ZIP (ps,[v;w])) body``),
("ce_def1", ``!h m env g x v ps body.
    plain g = T ==> buriCLWrappers$assoc g buriCLWrappers$program = SOME (ps,[body]) ==>
    LENGTH ps = 1 ==> ceval m h env x = CRet v ==>
    ceval (SUC m) h env (SL [Sy g;x]) = ceval m h (ZIP (ps,[v])) body``),
 ("spelling_inj", ``!x y. buriNative$spelling x = buriNative$spelling y ==> x = y``),
 ("zs_eqb", ``!x y. buriCLLowering$sv_eqb (zs x) (zs y) = (x = y)``),
 ("cdata_num", ``!a. cdata a ==> buriCLWrappers$is_num a = T ==> ?z. a = zs z``),
 ("numeric_tail", ``!h. sbcl_equality_ops h ==> !m x b. cdata b ==>
    ceval (SUC (SUC (SUC m))) h (env2 (zs x) b)
      (SL [Sy "AND"; SL [Sy "NUMBERP"; Sy "Y"]; SL [Sy "="; Sy "X"; Sy "Y"]]) =
    CRet (hb (buriCLLowering$sv_eqb (zs x) b))``),
 ("absequal_data", ``!h. sbcl_equality_ops h ==> !a b n.
    cdata a ==> cdata b ==> n >= cbound a ==>
    ceval n h (env2 a b) absequal_body = CRet (hb (buriCLLowering$sv_eqb a b))``),
 ("equal_data", ``!h. sbcl_equality_ops h ==> !a b n.
    cdata a ==> cdata b ==> n >= SUC (SUC (SUC (cbound a))) ==>
    ceval n h (env2 a b) (bool_body "shen-cl.absequal" ["X"; "Y"]) =
    CRet (buriCLLowering$VSym (if buriCLLowering$sv_eqb a b then "true" else "false"))``),
 ("eq_rewrite_safe", ``!h. sbcl_equality_ops h ==> !x d n.
    cdata x ==> cdata d ==> buriCLLowering$symbolic d = T ==> n >= cbound x ==>
    h "EQ" [x;d] = ceval n h (env2 x d) absequal_body``),
("model_equality_ops", ``sbcl_equality_ops model_h``),
 ("eq_rewrite_unsafe", ``!d n. cdata d ==> buriCLLowering$symbolic d = F ==> n >= cbound d ==>
   model_h "EQ" [d;d] = CRet buriCLLowering$VNil /\
   ceval n model_h (env2 d d) absequal_body = CRet host_true``),
 ("ce_let", ``!h m env x init body r. ceval m h env init = r ==>
   ceval (SUC m) h env (SL [Sy "LET"; SL [SL [Sy x;init]];body]) =
   (case r of CRet v => ceval m h ((x,v)::env) body | other_result => other_result)``),
 ("ce_or_left", ``!h m env x y v. ceval m h env x = CRet v ==> truthy v = T ==>
   ceval (SUC m) h env (SL [Sy "OR";x;y]) = CRet v``),
 ("dp_int", ``!h ratio to_double one_d div0. sbcl_arith_ops h ratio to_double one_d div0 ==>
   !m env v z. ceval (SUC (SUC (SUC m))) h env v = CRet (zs z) ==>
   ceval (SUC (SUC (SUC (SUC m)))) h env (SL [Sy "shen-cl.double-precision";v]) = CRet (zs z)``),
 ("and_fx", ``!h ratio to_double one_d div0. sbcl_arith_ops h ratio to_double one_d div0 ==>
   !m x y. ?r. ceval (SUC (SUC (SUC (SUC m)))) h (env2 (zs x) (zs y))
     (SL [Sy "AND";fx "X";fx "Y"]) = CRet (hb r) /\
   (!z. h "TYPEP" [zs z;buriCLLowering$VSym "FIXNUM"] = CRet host_true ==> r = T \/ T)``),
 ("and_df", ``!h ratio to_double one_d div0. sbcl_arith_ops h ratio to_double one_d div0 ==>
   !m x y. ceval (SUC (SUC (SUC (SUC m)))) h (env2 (zs x) (zs y))
     (SL [Sy "AND";df "X";df "Y"]) = CRet buriCLLowering$VNil``),
 ("dp_args", ``!h ratio to_double one_d div0. sbcl_arith_ops h ratio to_double one_d div0 ==>
   !m x y g. plain g = T ==> assoc g program = NONE ==>
   ceval (SUC (SUC (SUC (SUC (SUC m))))) h (env2 (zs x) (zs y))
     (SL [Sy g;dp "X";dp "Y"]) = h g [zs x;zs y]``),
("additive_int", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==>
   !g opr. plain g = T ==> assoc g program = NONE ==>
   (!x y. h g [zs x; zs y] = CRet (zs (opr x y))) ==>
   !x y n. n >= 10 ==> ceval n h (env2 (zs x) (zs y)) (additive_body g) = CRet (zs (opr x y))``),
 ("add_int", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==>
   !x y n. n >= 10 ==> ceval n h (env2 (zs x) (zs y)) (additive_body "+") = CRet (zs (x + y))``),
 ("subtract_int", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==>
   !x y n. n >= 10 ==> ceval n h (env2 (zs x) (zs y)) (additive_body "-") = CRet (zs (x - y))``),
 ("zs0", ``zs 0 = buriCLLowering$VNum "0"``),
 ("multiply_int", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==>
   !x y n. n >= 10 ==> ceval n h (env2 (zs x) (zs y)) multiply_body = CRet (zs (x * y))``),
 ("multiply_zero_absorbs_symbol", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==>
   !s n. n >= 10 ==>
   ceval n h (env2 (zs 0) (buriCLLowering$VSym s)) multiply_body = CRet (zs 0) /\
   (!Pr st t. buriKLPrimitives$rule_arith Pr PMul (λa b. a * b)
     [buriKLValue$VNum (NInt 0); buriKLValue$VSym t] st = buriKLPrimitives$dom PMul)``),
 ("divide_int", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==>
   !x y n. n >= 10 ==> ceval n h (env2 (zs x) (zs y)) divide_body =
     (if y = 0 then CRaise div0 else if x % y = 0 then CRet (zs (x / y)) else CRet (to_double x y))``),
 ("arith_refines_rules", ``!h ratio to_double one_d div0.
   sbcl_arith_ops h ratio to_double one_d div0 ==>
   !Pr st x y n. n >= 10 ==>
   (buriKLPrimitives$rule_arith Pr PAdd (λa b. a + b) [buriKLValue$VNum (NInt x); buriKLValue$VNum (NInt y)] st =
      buriKLPrimitives$ret (buriKLValue$VNum (NInt (x + y))) st /\
    ceval n h (env2 (zs x) (zs y)) (additive_body "+") = CRet (zs (x + y))) /\
   (buriKLPrimitives$rule_arith Pr PSub (λa b. a - b) [buriKLValue$VNum (NInt x); buriKLValue$VNum (NInt y)] st =
      buriKLPrimitives$ret (buriKLValue$VNum (NInt (x - y))) st /\
    ceval n h (env2 (zs x) (zs y)) (additive_body "-") = CRet (zs (x - y))) /\
   (buriKLPrimitives$rule_arith Pr PMul (λa b. a * b) [buriKLValue$VNum (NInt x); buriKLValue$VNum (NInt y)] st =
      buriKLPrimitives$ret (buriKLValue$VNum (NInt (x * y))) st /\
    ceval n h (env2 (zs x) (zs y)) multiply_body = CRet (zs (x * y))) /\
   ((y = 0 /\ buriKLPrimitives$rule_div Pr [buriKLValue$VNum (NInt x); buriKLValue$VNum (NInt y)] st =
      buriKLPrimitives$throw XDivZero /\ ceval n h (env2 (zs x) (zs y)) divide_body = CRaise div0) \/
    (y <> 0 /\ x % y = 0 /\
     buriKLPrimitives$rule_div Pr [buriKLValue$VNum (NInt x); buriKLValue$VNum (NInt y)] st =
      buriKLPrimitives$ret (buriKLValue$VNum (NInt (x / y))) st /\
     ceval n h (env2 (zs x) (zs y)) divide_body = CRet (zs (x / y))) \/
    (y <> 0 /\ x % y <> 0 /\
     buriKLPrimitives$rule_div Pr [buriKLValue$VNum (NInt x); buriKLValue$VNum (NInt y)] st =
      buriKLPrimitives$ret (buriKLValue$VNum (Pr.int_div_inexact x y)) st /\
     ceval n h (env2 (zs x) (zs y)) divide_body = CRet (to_double x y)))``),
 ("zinv_zs", ``!z. zinv (buriNative$spelling z) = SOME z``),
 ("model_arith_ops", ``sbcl_arith_ops model_arith mratio mdouble (buriCLLowering$VObj 1) (buriCLLowering$VObj 3)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL CLWrappers.CLWrappers." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CLWrappers.CLWrappers." goals;
val _ = export_theory();
