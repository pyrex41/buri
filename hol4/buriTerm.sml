(* Serialize typed terms as inert, length-prefixed trees. Bound variables
   use de Bruijn indices. Constants and type operators retain theory names.
   This identifies a statement, never its truth or source correspondence. *)
structure buriTerm =
struct
  open HolKernel
  fun atom s = Int.toString (size s) ^ ":" ^ s
  fun ty t =
    if is_vartype t then "v" ^ atom (dest_vartype t)
    else let val {Thy,Tyop,Args} = dest_thy_type t
         in "t" ^ atom Thy ^ atom Tyop ^ atom (String.concat (map ty Args)) end
  fun index v [] = raise Fail "free variable in HOL goal"
    | index v (x::xs) = if aconv v x then 0 else 1 + index v xs
  fun tree env t =
    if is_var t then "b" ^ atom (Int.toString (index t env))
    else if is_const t then
      let val {Thy,Name,Ty} = dest_thy_const t
      in "c" ^ atom Thy ^ atom Name ^ ty Ty end
    else if is_comb t then
      let val (f,x) = dest_comb t in "a" ^ tree env f ^ tree env x end
    else let val (v,b) = dest_abs t in "l" ^ ty (type_of v) ^ tree (v::env) b end
  fun emit prefix goals =
    let val out = TextIO.openOut (current_theory () ^ ".terms")
        fun write (id,t) =
          if type_of t = bool then
            TextIO.output (out,prefix ^ id ^ "\t" ^ tree [] t ^ "\n")
          else raise Fail "non-propositional goal"
    in List.app write goals; TextIO.closeOut out end
end
