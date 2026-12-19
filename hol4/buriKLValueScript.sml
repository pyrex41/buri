open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory numposrepTheory ASCIInumbersTheory
     buriObservationTheory buriKLSyntaxTheory;
val _ = new_theory "buriKLValue";

Datatype:
 kl_exn = XUser (num list) | XUnboundVar (num list) | XUnboundGlobal (num list)
        | XUndefinedFun (num list) | XNotCallable | XNotBoolean | XArity
        | XPrim prim | XDivZero | XBounds | XCondFail | XBadDefinition
        | XIO io_error | XEvalKL
End
Datatype:
 value = VNum kl_number | VSym (num list) | VBool bool | VStr (num list) | VNil
       | VCons value value | VVec num | VStream num
       | VLam (num list) expr (((num list) # value) list)
       | VFrozen expr (((num list) # value) list)
       | VPartial (num list) (value list) | VExn kl_exn
End
Datatype:
 fundef = FPrim prim | FUser ((num list) list) expr
End
Definition fun_arity_def:
 (fun_arity (FPrim p) = prim_arity p) /\ (fun_arity (FUser ps e) = LENGTH ps)
End
Datatype:
 store = <| heap : (value list) list; gvals : ((num list) # value) list;
            gfuns : ((num list) # fundef) list |>
End
Definition lookup_def:
 (lookup x [] = NONE) /\
 (lookup x ((y,v)::xs) = if text_eqb x y then SOME v else lookup x xs)
End
Datatype:
 profile = <| inexact_op : prim -> kl_number -> kl_number -> kl_number option;
              inexact_cmp : prim -> kl_number -> kl_number -> bool;
              int_div_inexact : int -> int -> kl_number;
              float_text : num -> num list;
              str_other : value -> (num list) option;
              sys_message : kl_exn -> num list;
              absvector_fill : value;
              time_value : num list -> int -> kl_number option;
              stack_limit : num option;
              heap_limit : num option |>
End
Definition int_or_def:
 (int_or pf p f (NInt x) (NInt y) = SOME (NInt (f x y))) /\
 (int_or pf p f a b = pf.inexact_op p a b)
End
(* Only use HOL division for an exact quotient of nonzero divisor. *)
Definition num_div_def:
 num_div pf a b =
   if b = NInt 0 then NONE else
   case (a,b) of
     (NInt x,NInt y) => SOME (SOME (if x % y = 0 then NInt (x / y)
                                    else pf.int_div_inexact x y))
   | _ => SOME (pf.inexact_op PDiv a b)
End
Definition num_cmp_def:
 (num_cmp pf p (NInt x) (NInt y) =
   case p of PGt => x > y | PLt => x < y | PGe => x >= y | PLe => x <= y | _ => x = y) /\
 (num_cmp pf p a b = pf.inexact_cmp p a b)
End
Definition list_eq_def:
 (list_eq (f:value -> value -> bool option) [] [] = SOME T) /\
 (list_eq f (x::xs) (y::ys) =
    case f x y of SOME T => list_eq f xs ys | r => r) /\
 (list_eq f _ _ = SOME F)
End
Definition opaque_value_def:
 opaque_value v = case v of VLam _ _ _ => T | VFrozen _ _ => T
                          | VPartial _ _ => T | VExn _ => T | _ => F
End
Definition eq_go_def:
 (eq_go pf h recvec (VNum x) (VNum y) = SOME (num_cmp pf PEqual x y)) /\
 (eq_go pf h recvec (VSym x) (VSym y) = SOME (text_eqb x y)) /\
 (eq_go pf h recvec (VStr x) (VStr y) = SOME (text_eqb x y)) /\
 (eq_go pf h recvec (VBool x) (VBool y) = SOME (x=y)) /\
 (eq_go pf h recvec VNil VNil = SOME T) /\
 (eq_go pf h recvec (VCons a b) (VCons c d) =
   case eq_go pf h recvec a c of SOME T => eq_go pf h recvec b d | r => r) /\
 (eq_go pf h recvec (VStream i) (VStream j) = SOME (i=j)) /\
 (eq_go pf h recvec (VVec i) (VVec j) =
   if i=j then SOME T else if i < LENGTH h /\ j < LENGTH h
   then list_eq recvec (EL i h) (EL j h) else NONE) /\
 (eq_go pf h recvec a b =
   if opaque_value a /\ opaque_value b then NONE else SOME F)
End
Definition eq_depth_def:
 (eq_depth pf h 0 = (\a b. NONE)) /\
 (eq_depth pf h (SUC d) = eq_go pf h (eq_depth pf h d))
End
Definition kl_eq_def:
 kl_eq pf h a b = eq_depth pf h (SUC (LENGTH h)) a b
End
Definition dec_text_def:
 dec_text (z:int) = of_string (if z < 0 then #"-"::toString (Num (-z)) else toString (Num z))
End
Definition bool_text_def:
 bool_text b = of_string (if b then "true" else "false")
End
Definition scalar_ok_def:
 scalar_ok (z:int) <=> 0 <= z /\ z <= 1114111 /\ ~(55296 <= z /\ z <= 57343)
End
Definition heap_cells_def:
 heap_cells (h:(value list) list) = FOLDR (\v n. LENGTH v + n) 0 h
End
Definition alloc_ok_def:
 alloc_ok pf h n = case pf.heap_limit of NONE => T | SOME m => heap_cells h + n + 1 <= m
End
Definition replace_nth_def:
 (replace_nth n x [] = []) /\
 (replace_nth 0 x (y::ys) = x::ys) /\
 (replace_nth (SUC n) x (y::ys) = y::replace_nth n x ys)
End
(* The two positive list relations expand the nested folds over values. *)
Inductive vok:
 (!n k. vok n (VNum k)) /\
 (!n x. vok n (VSym x)) /\
 (!n b. vok n (VBool b)) /\
 (!n t. vok n (VStr t)) /\
 (!n. vok n VNil) /\
 (!n a d. vok n a /\ vok n d ==> vok n (VCons a d)) /\
 (!n i. i < n ==> vok n (VVec i)) /\
 (!n i. vok n (VStream i)) /\
 (!n env x b. vok_env n env ==> vok n (VLam x b env)) /\
 (!n env b. vok_env n env ==> vok n (VFrozen b env)) /\
 (!n args f. vok_args n args ==> vok n (VPartial f args)) /\
 (!n x. vok n (VExn x)) /\
 (!n. vok_args n []) /\
 (!n v vs. vok n v /\ vok_args n vs ==> vok_args n (v::vs)) /\
 (!n. vok_env n []) /\
 (!n x v vs. vok n v /\ vok_env n vs ==> vok_env n ((x,v)::vs))
End
Definition lok_def:
 lok n xs = EVERY (vok n) xs
End
Definition eok_def:
 eok n (env:((num list) # value) list) = EVERY (\p. vok n (SND p)) env
End
Definition store_ok_def:
 store_ok s <=> EVERY (lok (LENGTH s.heap)) s.heap /\ eok (LENGTH s.heap) s.gvals
End
val goals = [
 ("replace_nth_length", ``!n x xs. LENGTH (replace_nth n x xs) = LENGTH xs``),
 ("fold_lok", ``!n xs. FOLDR (\v acc. vok n v /\ acc) T xs <=> lok n xs``),
 ("fold_eok", ``!n env. FOLDR (\p acc. vok n (SND p) /\ acc) T env <=> eok n env``),
 ("value_rect'", ``!pv.
   (!k. pv (VNum k)) ==> (!x. pv (VSym x)) ==> (!b. pv (VBool b)) ==>
   (!s. pv (VStr s)) ==> pv VNil ==>
   (!a d. pv a ==> pv d ==> pv (VCons a d)) ==>
   (!i. pv (VVec i)) ==> (!i. pv (VStream i)) ==>
   (!x b env. EVERY (\p. pv (SND p)) env ==> pv (VLam x b env)) ==>
   (!b env. EVERY (\p. pv (SND p)) env ==> pv (VFrozen b env)) ==>
   (!f args. EVERY pv args ==> pv (VPartial f args)) ==>
   (!x. pv (VExn x)) ==> !v. pv v``),
 ("vok_mono", ``!v n m. n <= m ==> vok n v ==> vok m v``),
 ("lok_mono", ``!n m xs. n <= m ==> lok n xs ==> lok m xs``),
 ("eok_mono", ``!n m env. n <= m ==> eok n env ==> eok m env``),
 ("lookup_ok", ``!n x env v. eok n env ==> lookup x env = SOME v ==> vok n v``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm)
  then print ("BURI_GOAL KLValue.KLValue." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals;
val _ = buriTerm.emit "KLValue.KLValue." goals;
val _ = export_theory();
