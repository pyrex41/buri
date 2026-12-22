(* The online Shen folder handles quoted operands, leaving unsupported or
   ill-typed calls in their original first-order form. *)
Definition prSmall_def:
 prSmall v =
   case v of
     VNum (NInt n) => (~1073741824 < n) ∧ (n < &1073741824)
   | _ => F
End

Definition prResidual_def:
 prResidual f xs = packV (f::xs)
End
Definition prQuoted_def:
 prQuoted v = packV [atomV "q";v]
End
Definition prUnary_def:
 prUnary f xs a =
   if f = atomV "simple-error" then prResidual f xs else
   if f = atomV "hd" then
     (case a of VCons h _ => prQuoted h | _ => prResidual f xs)
   else if f = atomV "tl" then
     (case a of VCons _ tail => prQuoted tail | _ => prResidual f xs)
   else prResidual f xs
End
Definition prBinary_def:
 prBinary f xs a b =
   if f = atomV "=" then
     prQuoted (if a = b then atomV "true" else atomV "false")
   else if prSmall a ∧ prSmall b then
     (case (a,b) of
        (VNum (NInt x),VNum (NInt y)) =>
          if f = atomV "+" then prQuoted (VNum (NInt (x+y)))
          else if f = atomV "*" then prQuoted (VNum (NInt (x*y)))
          else prResidual f xs
      | _ => prResidual f xs)
   else prResidual f xs
End
Definition primitiveReplay_def:
 primitiveReplay f xs =
   if f = atomV "simple-error" then (case xs of [x] => SOME (prResidual f xs) | _ => NONE) else
   if f = atomV "hd" ∨ f = atomV "tl" then
     (case xs of [x] => (case unquoteV x of SOME a => SOME (prUnary f xs a) | NONE => SOME (prResidual f xs)) | _ => NONE)
   else if f = atomV "+" ∨ f = atomV "*" ∨ f = atomV "=" then
     (case xs of [x;y] =>
        (case (unquoteV x,unquoteV y) of
           (SOME a,SOME b) => SOME (prBinary f xs a b)
         | _ => SOME (prResidual f xs))
      | _ => NONE)
   else NONE
End
