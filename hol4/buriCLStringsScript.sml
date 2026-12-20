open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriNativeTheory buriPortReaderTheory buriPrims2SourcesTheory buriKLSyntaxTheory buriKLValueTheory buriKLPrimitivesTheory buriCLWrappersTheory buriCLContractsTheory buriCLLoweringTheory;
val _ = new_theory "buriCLStrings";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["err", "env1", "env2", "body", "params", "chr", "h", "s", "k", "bs", "op", "N"];
Definition err_def:
 err msg x = buriCLWrappers$SL [buriCLWrappers$Sy "ERROR"; buriCLLowering$VStr msg; buriCLWrappers$Sy x]
End

Definition tlstr_body_def:
 tlstr_body = buriCLWrappers$SL [buriCLWrappers$Sy "IF";
 buriCLWrappers$SL [buriCLWrappers$Sy "AND"; buriCLWrappers$SL [buriCLWrappers$Sy "STRINGP"; buriCLWrappers$Sy "X"]; buriCLWrappers$SL [buriCLWrappers$Sy "PLUSP"; buriCLWrappers$SL [buriCLWrappers$Sy "LENGTH"; buriCLWrappers$Sy "X"]]];
 buriCLWrappers$SL [buriCLWrappers$Sy "SUBSEQ"; buriCLWrappers$Sy "X"; buriCLLowering$VNum "1"];
 err "~S is not a non-empty string~%" "X"]
End

Definition string_to_n_body_def:
 string_to_n_body = buriCLWrappers$SL [buriCLWrappers$Sy "IF";
 buriCLWrappers$SL [buriCLWrappers$Sy "AND"; buriCLWrappers$SL [buriCLWrappers$Sy "STRINGP"; buriCLWrappers$Sy "S"]; buriCLWrappers$SL [buriCLWrappers$Sy "="; buriCLLowering$VNum "1"; buriCLWrappers$SL [buriCLWrappers$Sy "LENGTH"; buriCLWrappers$Sy "S"]]];
 buriCLWrappers$SL [buriCLWrappers$Sy "CHAR-CODE"; buriCLWrappers$SL [buriCLWrappers$Sy "CHAR"; buriCLWrappers$Sy "S"; buriCLLowering$VNum "0"]];
 err "~S is not a unit string~%" "S"]
End

Definition pos_body_def:
 pos_body = buriCLWrappers$SL [buriCLWrappers$Sy "COND";
 buriCLWrappers$SL [buriCLWrappers$SL [buriCLWrappers$Sy "NOT"; buriCLWrappers$SL [buriCLWrappers$Sy "STRINGP"; buriCLWrappers$Sy "X"]]; err "~A is not a string~%" "X"];
 buriCLWrappers$SL [buriCLWrappers$SL [buriCLWrappers$Sy "OR"; buriCLWrappers$SL [buriCLWrappers$Sy "NOT"; buriCLWrappers$SL [buriCLWrappers$Sy "INTEGERP"; buriCLWrappers$Sy "N"]]; buriCLWrappers$SL [buriCLWrappers$Sy "MINUSP"; buriCLWrappers$Sy "N"]; buriCLWrappers$SL [buriCLWrappers$Sy ">="; buriCLWrappers$Sy "N"; buriCLWrappers$SL [buriCLWrappers$Sy "LENGTH"; buriCLWrappers$Sy "X"]]];
     err "~A is not a natural number less than the length of the string~%" "N"];
 buriCLWrappers$SL [buriCLWrappers$Sy "T"; buriCLWrappers$SL [buriCLWrappers$Sy "MAKE-STRING"; buriCLLowering$VNum "1"; buriCLWrappers$Sy ":INITIAL-ELEMENT"; buriCLWrappers$SL [buriCLWrappers$Sy "CHAR"; buriCLWrappers$Sy "X"; buriCLWrappers$Sy "N"]]]]
End

Definition n_to_string_body_def:
 n_to_string_body = buriCLWrappers$SL [buriCLWrappers$Sy "LET";
 buriCLWrappers$SL [buriCLWrappers$SL [buriCLWrappers$Sy "C"; buriCLWrappers$SL [buriCLWrappers$Sy "AND"; buriCLWrappers$SL [buriCLWrappers$Sy "INTEGERP"; buriCLWrappers$Sy "N"]; buriCLWrappers$SL [buriCLWrappers$Sy "NOT"; buriCLWrappers$SL [buriCLWrappers$Sy "MINUSP"; buriCLWrappers$Sy "N"]];
                     buriCLWrappers$SL [buriCLWrappers$Sy "<"; buriCLWrappers$Sy "N"; buriCLWrappers$Sy "CHAR-CODE-LIMIT"]; buriCLWrappers$SL [buriCLWrappers$Sy "CODE-CHAR"; buriCLWrappers$Sy "N"]]]];
 buriCLWrappers$SL [buriCLWrappers$Sy "IF"; buriCLWrappers$Sy "C"; buriCLWrappers$SL [buriCLWrappers$Sy "MAKE-STRING"; buriCLLowering$VNum "1"; buriCLWrappers$Sy ":INITIAL-ELEMENT"; buriCLWrappers$Sy "C"];
     err "~A is not a natural number~%" "N"]]
End

Definition get_address_body_def:
 get_address_body = buriCLWrappers$SL [buriCLWrappers$Sy "SVREF"; buriCLWrappers$Sy "VECTOR"; buriCLWrappers$Sy "N"]
End

Definition intern_body_def:
 intern_body = buriCLWrappers$SL [buriCLWrappers$Sy "INTERN"; buriCLWrappers$SL [buriCLWrappers$Sy "shen-cl.process-intern"; buriCLWrappers$Sy "STRING"]]
End

Definition admit_one_def:
 admit_one src name ps expected =
   case buriPortReader$read T src of
     SOME [d] =>
       (case buriCLWrappers$defun_of d of
          SOME (f,(qs,[b])) => f = name /\ qs = ps /\ buriCLLowering$sv_eqb b expected
        | _ => F)
   | _ => F
End

Definition cl_string_ops_def:
 cl_string_ops (h:string -> buriCLLowering$sv list -> buriCLWrappers$cres)
               (chr:char -> buriCLLowering$sv) (cchar:int -> buriCLLowering$sv) =
   ((!s. h "LENGTH" [buriCLLowering$VStr s] = buriCLWrappers$CRet (buriCLWrappers$zs (&(LENGTH s)))) /\
    (!z. h "PLUSP" [buriCLWrappers$zs z] = buriCLWrappers$CRet (buriCLWrappers$hb (z > 0))) /\
    (!z. h "MINUSP" [buriCLWrappers$zs z] = buriCLWrappers$CRet (buriCLWrappers$hb (z < 0))) /\
    (!x y. h ">=" [buriCLWrappers$zs x;buriCLWrappers$zs y] = buriCLWrappers$CRet (buriCLWrappers$hb (x >= y))) /\
    (!x y. h "<" [buriCLWrappers$zs x;buriCLWrappers$zs y] = buriCLWrappers$CRet (buriCLWrappers$hb (x < y))) /\
    (!x y. h "=" [buriCLWrappers$zs x;buriCLWrappers$zs y] = buriCLWrappers$CRet (buriCLWrappers$hb (x = y))) /\
    (!z. h "INTEGERP" [buriCLWrappers$zs z] = buriCLWrappers$CRet buriCLWrappers$host_true) /\
    (!c s. h "SUBSEQ" [buriCLLowering$VStr (c::s);buriCLWrappers$zs 1] = buriCLWrappers$CRet (buriCLLowering$VStr s)) /\
    (!s k c. oEL k s = SOME c ==> h "CHAR" [buriCLLowering$VStr s;buriCLWrappers$zs (&k)] = buriCLWrappers$CRet (chr c)) /\
    (!c. h "CHAR-CODE" [chr c] = buriCLWrappers$CRet (buriCLWrappers$zs (&(ORD c)))) /\
    (!c. h "MAKE-STRING" [buriCLWrappers$zs 1;buriCLLowering$VSym ":INITIAL-ELEMENT";chr c] = buriCLWrappers$CRet (buriCLLowering$VStr [c])) /\
    (!z. 0 <= z /\ z < 1114112 ==> h "CODE-CHAR" [buriCLWrappers$zs z] = buriCLWrappers$CRet (cchar z) /\ cchar z <> buriCLLowering$VNil) /\
    (!z. 0 <= z /\ z < 256 ==> cchar z = chr (CHR (Num z))) /\
    (!z. 0 <= z /\ z < 1114112 ==> ?r. h "MAKE-STRING" [buriCLWrappers$zs 1;buriCLLowering$VSym ":INITIAL-ELEMENT";cchar z] = buriCLWrappers$CRet r) /\
    (!args. ?e. h "ERROR" args = buriCLWrappers$CRaise e))
End

Definition cl_vector_ops_def:
 cl_vector_ops h (vec:buriCLLowering$sv list -> buriCLLowering$sv) =
   ((!xs k x. oEL k xs = SOME x ==> h "SVREF" [vec xs;buriCLWrappers$zs (&k)] = buriCLWrappers$CRet x) /\
    (!xs z. ~(0 <= z /\ z < &(LENGTH xs)) ==> ?e. h "SVREF" [vec xs;buriCLWrappers$zs z] = buriCLWrappers$CRaise e))
End

Definition plain_name_def:
 (plain_name ([]:string) = T) /\
 (plain_name (c::r) = (~(c = #"#" \/ c = #"'" \/ c = CHR 96 \/ c = #"|") /\ plain_name r))
End

Definition cl_intern_ops_def:
 cl_intern_ops h =
   ((!s. h "INTERN" [buriCLLowering$VStr s] = buriCLWrappers$CRet (buriCLLowering$VSym s)) /\
    (!s. plain_name s = T ==> h "shen-cl.process-intern" [buriCLLowering$VStr s] = buriCLWrappers$CRet (buriCLLowering$VStr s)) /\
    (!v. buriCLLowering$is_str v = F ==> ?e. h "shen-cl.process-intern" [v] = buriCLWrappers$CRaise e))
End

Inductive rep_c:
 (!z. rep_c (buriKLValue$VNum (buriKLSyntax$NInt z)) (buriCLWrappers$zs z)) /\
 (!s. rep_c (buriKLValue$VStr (buriKLSyntax$of_string s)) (buriCLLowering$VStr s)) /\
 (!s. s <> "true" /\ s <> "false" ==> rep_c (buriKLValue$VSym (buriKLSyntax$of_string s)) (buriCLLowering$VSym s)) /\
 (!b. rep_c (buriKLValue$VBool b) (buriCLLowering$VSym (if b then "true" else "false"))) /\
 rep_c buriKLValue$VNil buriCLLowering$VNil /\
 (!a a' d d'. rep_c a a' /\ rep_c d d' ==> rep_c (buriKLValue$VCons a d) (buriCLLowering$VCons a' d'))
End

Definition refines_def:
 refines ks r c =
   ((?k v. r = buriKLPrimitives$ret k ks /\ rep_c k v /\ c = buriCLWrappers$CRet v) \/
    ((?x. r = buriKLPrimitives$throw x) /\ ?e. c = buriCLWrappers$CRaise e))
End

Definition consts_def:
 consts = [(":INITIAL-ELEMENT",buriCLLowering$VSym ":INITIAL-ELEMENT");("CHAR-CODE-LIMIT",buriCLWrappers$zs 1114112)]
End

Definition env1_def:
 env1 x v = (x,v)::consts
End

Definition env2_def:
 env2 x v y w = (x,v)::(y,w)::consts
End

Definition pos_or_def:
 pos_or = buriCLWrappers$SL [buriCLWrappers$Sy "OR"; buriCLWrappers$SL [buriCLWrappers$Sy "NOT"; buriCLWrappers$SL [buriCLWrappers$Sy "INTEGERP"; buriCLWrappers$Sy "N"]];
   buriCLWrappers$SL [buriCLWrappers$Sy "MINUSP"; buriCLWrappers$Sy "N"]; buriCLWrappers$SL [buriCLWrappers$Sy ">="; buriCLWrappers$Sy "N"; buriCLWrappers$SL [buriCLWrappers$Sy "LENGTH"; buriCLWrappers$Sy "X"]]]
End
Definition nts_and_def:
 nts_and = buriCLWrappers$SL [buriCLWrappers$Sy "AND"; buriCLWrappers$SL [buriCLWrappers$Sy "INTEGERP"; buriCLWrappers$Sy "N"]; buriCLWrappers$SL [buriCLWrappers$Sy "NOT"; buriCLWrappers$SL [buriCLWrappers$Sy "MINUSP"; buriCLWrappers$Sy "N"]];
   buriCLWrappers$SL [buriCLWrappers$Sy "<"; buriCLWrappers$Sy "N"; buriCLWrappers$Sy "CHAR-CODE-LIMIT"]; buriCLWrappers$SL [buriCLWrappers$Sy "CODE-CHAR"; buriCLWrappers$Sy "N"]]
End
Definition in_range_def:
 in_range (z:int) = (0 <= z /\ z < 1114112)
End

Definition mchr_def:
 mchr (c:char) = buriCLLowering$VCons (buriCLLowering$VSym "CHAR") (buriCLLowering$VStr [c])
End
Definition mcchar_def:
 mcchar (z:int) = mchr (CHR ((if z < 0 then 0 else Num z) MOD 256))
End
Definition mvec_def:
 mvec xs = buriCLLowering$VCons (buriCLLowering$VSym "VEC") (buriCLWrappers$SL xs)
End
Definition zop_def:
 zop f t = case buriCLWrappers$zinv t of SOME z => f z | NONE => buriCLWrappers$CUnsup
End
Definition model_strings_def:
 model_strings f vs =
   case (f,vs) of
     ("LENGTH",[buriCLLowering$VStr s]) => buriCLWrappers$CRet (buriCLWrappers$zs (&(LENGTH s)))
   | ("PLUSP",[buriCLLowering$VNum t]) => zop (λz. buriCLWrappers$CRet (buriCLWrappers$hb (z > 0))) t
   | ("MINUSP",[buriCLLowering$VNum t]) => zop (λz. buriCLWrappers$CRet (buriCLWrappers$hb (z < 0))) t
   | (">=",[buriCLLowering$VNum t;buriCLLowering$VNum u]) => zop (λx. zop (λy. buriCLWrappers$CRet (buriCLWrappers$hb (x >= y))) u) t
   | ("<",[buriCLLowering$VNum t;buriCLLowering$VNum u]) => zop (λx. zop (λy. buriCLWrappers$CRet (buriCLWrappers$hb (x < y))) u) t
   | ("SUBSEQ",[buriCLLowering$VStr (_::s);buriCLLowering$VNum "1"]) => buriCLWrappers$CRet (buriCLLowering$VStr s)
   | ("CHAR",[buriCLLowering$VStr s;buriCLLowering$VNum t]) =>
       zop (λz. case oEL (if z < 0 then 0 else Num z) s of
                  SOME c => buriCLWrappers$CRet (mchr c) | NONE => buriCLWrappers$CUnsup) t
   | ("CHAR-CODE",[buriCLLowering$VCons (buriCLLowering$VSym "CHAR") (buriCLLowering$VStr [c])]) => buriCLWrappers$CRet (buriCLWrappers$zs (&(ORD c)))
   | ("MAKE-STRING",[_;_;buriCLLowering$VCons (buriCLLowering$VSym "CHAR") (buriCLLowering$VStr t)]) => buriCLWrappers$CRet (buriCLLowering$VStr t)
   | ("CODE-CHAR",[buriCLLowering$VNum t]) => zop (λz. buriCLWrappers$CRet (mcchar z)) t
   | ("ERROR",_) => buriCLWrappers$CRaise buriCLLowering$VNil
   | ("SVREF",[buriCLLowering$VCons (buriCLLowering$VSym "VEC") l;buriCLLowering$VNum t]) =>
       (case buriPortReader$to_list l of
          SOME xs => zop (λz. if 0 <= z then
                    (case oEL (Num z) xs of SOME x => buriCLWrappers$CRet x | NONE => buriCLWrappers$CRaise buriCLLowering$VNil)
                  else buriCLWrappers$CRaise buriCLLowering$VNil) t
        | NONE => buriCLWrappers$CUnsup)
   | ("INTERN",[buriCLLowering$VStr s]) => buriCLWrappers$CRet (buriCLLowering$VSym s)
   | ("shen-cl.process-intern",[buriCLLowering$VStr s]) => buriCLWrappers$CRet (buriCLLowering$VStr s)
   | ("shen-cl.process-intern",[_]) => buriCLWrappers$CRaise buriCLLowering$VNil
   | _ => buriCLContracts$model_host f vs
End

val goals = [
("cl_strings_admitted", ``
   admit_one buriPrims2Sources$cl_tlstr_source "tlstr" ["X"] tlstr_body = T /\
   admit_one buriPrims2Sources$cl_string_to_n_source "string->n" ["S"] string_to_n_body = T /\
   admit_one buriPrims2Sources$cl_pos_source "pos" ["X";"N"] pos_body = T /\
   admit_one buriPrims2Sources$cl_n_to_string_source "n->string" ["N"] n_to_string_body = T /\
   admit_one buriPrims2Sources$cl_get_address_source "<-address" ["VECTOR";"N"] get_address_body = T /\
   admit_one buriPrims2Sources$cl_intern_source "intern" ["STRING"] intern_body = T``),
 ("of_string_length", ``!s. LENGTH (buriKLSyntax$of_string s) = LENGTH s``),
 ("of_string_nth", ``!s k.
   (if k < LENGTH (buriKLSyntax$of_string s) then SOME (EL k (buriKLSyntax$of_string s)) else NONE) =
   OPTION_MAP ORD (if k < LENGTH s then SOME (EL k s) else NONE)``),
 ("is_num_rep", ``!k v. rep_c k v ==> buriCLLowering$is_num v = T ==>
   ?z. k = buriKLValue$VNum (buriKLSyntax$NInt z) /\ v = buriCLWrappers$zs z``),
 ("is_str_rep", ``!k v. rep_c k v ==> buriCLLowering$is_str v = T ==>
   ?s. k = buriKLValue$VStr (buriKLSyntax$of_string s) /\ v = buriCLLowering$VStr s``),
 ("zs_num", ``!z. buriCLLowering$is_num (buriCLWrappers$zs z) = T``),
 ("ce_lit", ``!h m env v.
   (case v of buriCLLowering$VNum _ => T | buriCLLowering$VStr _ => T | _ => F) ==>
   buriCLWrappers$ceval (SUC m) h env v = buriCLWrappers$CRet v``),
 ("ce_host3", ``!h m env g x y z a b c r.
   buriCLWrappers$plain g = T ==> buriCLWrappers$assoc g buriCLWrappers$program = NONE ==>
   buriCLWrappers$ceval m h env x = buriCLWrappers$CRet a ==> buriCLWrappers$ceval m h env y = buriCLWrappers$CRet b ==> buriCLWrappers$ceval m h env z = buriCLWrappers$CRet c ==>
   h g [a;b;c] = r ==> buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy g;x;y;z]) = r``),
 ("ce_or3", ``!h m env x y z v. buriCLWrappers$ceval m h env x = buriCLWrappers$CRet v ==>
   buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy "OR";x;y;z]) =
   (if buriCLWrappers$truthy v then buriCLWrappers$CRet v else buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy "OR";y;z]))``),
 ("ce_and4", ``!h m env x y z w v. buriCLWrappers$ceval m h env x = buriCLWrappers$CRet v ==>
   buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy "AND";x;y;z;w]) =
   (if buriCLWrappers$truthy v then buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy "AND";y;z;w]) else buriCLWrappers$CRet buriCLLowering$VNil)``),
 ("ce_err", ``!h chr cchar. cl_string_ops h chr cchar ==>
   !m env msg x v. x <> "T" ==> buriCLLowering$lookup x env = SOME v ==>
   ?e. buriCLWrappers$ceval (SUC (SUC m)) h env (err msg x) = buriCLWrappers$CRaise e``),
 ("stringp_step", ``!h. buriCLContracts$cl_host_ops h ==>
   !m env x v. x <> "T" ==> buriCLLowering$lookup x env = SOME v ==>
   buriCLWrappers$ceval (SUC (SUC m)) h env (buriCLWrappers$SL [buriCLWrappers$Sy "STRINGP";buriCLWrappers$Sy x]) = buriCLWrappers$CRet (buriCLWrappers$hb (buriCLLowering$is_str v))``),
("integerp_nonnum", ``!h. cl_host_ops h ==> !v. buriCLLowering$is_num v = F ==>
   h "INTEGERP" [v] = CRet buriCLLowering$VNil``),
 ("tlstr_body_spec", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !v n. n >= 6 ==>
   (case v of buriCLLowering$VStr (c::s) => ceval n h (env1 "X" v) tlstr_body = CRet (buriCLLowering$VStr s)
    | _ => ?e. ceval n h (env1 "X" v) tlstr_body = CRaise e)``),
 ("tlstr_refines", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !k v ks n. n >= 6 ==> rep_c k v ==>
   refines ks (buriKLPrimitives$rule_tlstr [k] ks) (ceval n h (env1 "X" v) tlstr_body)``),
 ("s2n_test", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !m s. ceval (SUC (SUC (SUC (SUC (SUC m))))) h (env1 "S" (buriCLLowering$VStr s))
     (SL [Sy "AND";SL [Sy "STRINGP";Sy "S"];SL [Sy "=";buriCLLowering$VNum "1";SL [Sy "LENGTH";Sy "S"]]]) =
   CRet (hb ((1:int) = &(LENGTH s)))``),
 ("string_to_n_body_spec", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !v n. n >= 7 ==>
   (case v of buriCLLowering$VStr [c] => ceval n h (env1 "S" v) string_to_n_body = CRet (zs (&(ORD c)))
    | _ => ?e. ceval n h (env1 "S" v) string_to_n_body = CRaise e)``),
 ("string_to_n_refines", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !k v ks n. n >= 7 ==> rep_c k v ==> (!s. v = buriCLLowering$VStr s ==> LENGTH s <= 1) ==>
   refines ks (buriKLPrimitives$rule_string_to_n [k] ks) (ceval n h (env1 "S" v) string_to_n_body)``),
 ("string_to_n_long", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !c d r ks n. n >= 7 ==>
   buriKLPrimitives$rule_string_to_n [buriKLValue$VStr (buriKLSyntax$of_string (c::d::r))] ks =
     buriKLPrimitives$ret (buriKLValue$VNum (buriKLSyntax$NInt (&(ORD c)))) ks /\
   ?e. ceval n h (env1 "S" (buriCLLowering$VStr (c::d::r))) string_to_n_body = CRaise e``),
 ("get_some", ``!(s:string) k. k < LENGTH s ==> ?c. (if k < LENGTH s then SOME (EL k s) else NONE) = SOME c``),
 ("pos_or_int", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !m s z. ceval (SUC (SUC (SUC (SUC m)))) h (buriCLStrings$env2 "X" (buriCLLowering$VStr s) "N" (zs z)) pos_or =
     CRet (hb (z < 0 \/ z >= &(LENGTH s)))``),
 ("pos_or_nonint", ``!h. cl_host_ops h ==> !m s w. buriCLLowering$is_num w = F ==>
   ceval (SUC (SUC (SUC (SUC m)))) h (buriCLStrings$env2 "X" (buriCLLowering$VStr s) "N" w) pos_or = CRet host_true``),
 ("not_stringp", ``!h. cl_host_ops h ==> !m env x v. (x = "T") = F ==> buriCLLowering$lookup x env = SOME v ==>
   ceval (SUC (SUC (SUC m))) h env (SL [Sy "NOT";SL [Sy "STRINGP";Sy x]]) = CRet (hb (~buriCLLowering$is_str v))``),
 ("pos_refines", ``!h chr cchar. cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !k1 v1 k2 v2 ks n. n >= 6 ==> rep_c k1 v1 ==> rep_c k2 v2 ==>
   refines ks (buriKLPrimitives$rule_pos [k1;k2] ks) (ceval n h (buriCLStrings$env2 "X" v1 "N" v2) pos_body)``),
("nts_and_int", ``!h chr cchar. buriCLContracts$cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !m z. buriCLWrappers$ceval (SUC (SUC (SUC (SUC (SUC m))))) h (env1 "N" (buriCLWrappers$zs z)) nts_and =
    buriCLWrappers$CRet (if in_range z then cchar z else buriCLLowering$VNil)``),
 ("n_to_string_int", ``!h chr cchar. buriCLContracts$cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !z n. n >= 8 ==>
    if in_range z then ?r. buriCLWrappers$ceval n h (env1 "N" (buriCLWrappers$zs z)) n_to_string_body = buriCLWrappers$CRet r /\
      ((z < 256) ==> r = buriCLLowering$VStr [CHR ((if z < 0 then 0 else Num z) MOD 256)])
    else ?e. buriCLWrappers$ceval n h (env1 "N" (buriCLWrappers$zs z)) n_to_string_body = buriCLWrappers$CRaise e``),
 ("n_to_string_nonnum", ``!h chr cchar. buriCLContracts$cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !v n. n >= 8 ==> buriCLLowering$is_num v = F ==>
    ?e. buriCLWrappers$ceval n h (env1 "N" v) n_to_string_body = buriCLWrappers$CRaise e``),
 ("scalar_ok_iff", ``!z. (buriKLValue$scalar_ok z = T) <=> ((0 <= z /\ z <= 1114111) /\ ~ (55296 <= z /\ z <= 57343))``),
 ("n_to_string_refines", ``!h chr cchar. buriCLContracts$cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !k v ks n. n >= 8 ==> rep_c k v ==>
    (!z. k = buriKLValue$VNum (buriKLSyntax$NInt z) ==> (z < 256) \/ ~ (0 <= z /\ z < 1114112)) ==>
    refines ks (buriKLPrimitives$rule_n_to_string [k] ks) (buriCLWrappers$ceval n h (env1 "N" v) n_to_string_body)``),
 ("n_to_string_scalar", ``!h chr cchar. buriCLContracts$cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !z ks n. n >= 8 ==> buriKLValue$scalar_ok z = T ==>
    buriKLPrimitives$rule_n_to_string [buriKLValue$VNum (buriKLSyntax$NInt z)] ks = buriKLPrimitives$ret (buriKLValue$VStr [Num z]) ks /\
    ?r. buriCLWrappers$ceval n h (env1 "N" (buriCLWrappers$zs z)) n_to_string_body = buriCLWrappers$CRet r``),
 ("n_to_string_surrogate", ``!h chr cchar. buriCLContracts$cl_host_ops h ==> cl_string_ops h chr cchar ==>
   !z ks n. n >= 8 ==> (55296 <= z /\ z <= 57343) ==>
    (?x. buriKLPrimitives$rule_n_to_string [buriKLValue$VNum (buriKLSyntax$NInt z)] ks = buriKLPrimitives$throw x) /\
    ?r. buriCLWrappers$ceval n h (env1 "N" (buriCLWrappers$zs z)) n_to_string_body = buriCLWrappers$CRet r``),
 ("get_address_svref", ``!h v w n. n >= 3 ==>
    buriCLWrappers$ceval n h (env2 "VECTOR" v "N" w) get_address_body = h "SVREF" [v; w]``),
 ("forall2_nth", ``!(P : 'a -> 'b -> bool) xs ys k x. LIST_REL P xs ys ==> buriKLPrimitives$nth_opt xs k = SOME x ==>
    ?y. buriKLPrimitives$nth_opt ys k = SOME y /\ P x y``),
 ("get_address_refines", ``!h vec. cl_vector_ops h vec ==>
   !l cells xs z ks n. n >= 3 ==>
    buriKLPrimitives$nth_opt ks.heap l = SOME cells ==> LIST_REL rep_c cells xs ==>
    refines ks (buriKLPrimitives$rule_address_get [buriKLValue$VVec l; buriKLValue$VNum (buriKLSyntax$NInt z)] ks)
      (buriCLWrappers$ceval n h (env2 "VECTOR" (vec xs) "N" (buriCLWrappers$zs z)) get_address_body)``),
 ("intern_body_plain", ``!h. cl_intern_ops h ==>
   !s n. n >= 4 ==> plain_name s = T ==>
    buriCLWrappers$ceval n h (env1 "STRING" (buriCLLowering$VStr s)) intern_body = buriCLWrappers$CRet (buriCLLowering$VSym s)``),
 ("raise1", ``!h m env g x e. buriCLWrappers$plain g = T ==> buriCLWrappers$ceval m h env x = buriCLWrappers$CRaise e ==>
    buriCLWrappers$ceval (SUC m) h env (buriCLWrappers$SL [buriCLWrappers$Sy g; x]) = buriCLWrappers$CRaise e``),
 ("intern_refines", ``!h. cl_intern_ops h ==>
   !k v ks n. n >= 4 ==> rep_c k v ==>
    (!s. v = buriCLLowering$VStr s ==> plain_name s = T) ==>
    refines ks (buriKLPrimitives$rule_intern [k] ks) (buriCLWrappers$ceval n h (env1 "STRING" v) intern_body)``),
 ("zop_zs", ``!f z. zop f (buriNative$spelling z) = f z``),
 ("model_strings_ops", ``buriCLContracts$cl_host_ops model_strings /\
    cl_string_ops model_strings mchr mcchar /\ cl_vector_ops model_strings mvec /\ cl_intern_ops model_strings``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL CLStrings.CLStrings." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CLStrings.CLStrings." goals;
val _ = export_theory();
