open HolKernel Parse boolLib bossLib arithmeticTheory listTheory sortingTheory
     stringTheory buriChezNpReaderTheory;
val _ = new_theory "buriChezPrimBlocks";

Definition ref_key_def:
 ref_key x = case x of Ref n => n | Def n _ => n | _ => 0
End
Definition is_ref_def:
 is_ref x = case x of Ref _ => T | _ => F
End
Definition insert_by_key_def:
 (insert_by_key x [] = [x]) /\
 (insert_by_key x (y::r) =
   if ref_key x <= ref_key y then x::y::r else y::insert_by_key x r)
End
Definition sort_refs_def:
 sort_refs l = FOLDR insert_by_key [] l
End
Definition canon_last_def:
 canon_last ys =
   case REVERSE ys of
     Lst bs::front =>
       if EVERY is_ref bs then REVERSE (Lst (sort_refs bs)::front) else ys
   | _ => ys
End

(* block_canon_list is the local recursion go from ChezPrimBlocks.v. *)
Definition block_canon_def:
 (block_canon (Atom a) = Atom a) /\
 (block_canon (Str s) = Str s) /\
 (block_canon (Ref n) = Ref n) /\
 (block_canon (Lst xs) =
    let ys = block_canon_list xs in
    case ys of
      Atom kw::_ => if kw = "lambda" then Lst (canon_last ys) else Lst ys
    | _ => Lst ys) /\
 (block_canon (Vec xs) = Vec (block_canon_list xs)) /\
 (block_canon (Rec xs) = Rec (block_canon_list xs)) /\
 (block_canon (Dot xs t) = Dot (block_canon_list xs) (block_canon t)) /\
 (block_canon (Def n y) = Def n (block_canon y)) /\
 (block_canon_list [] = []) /\
 (block_canon_list (y::ys) = block_canon y::block_canon_list ys)
End
Definition check_block_order_def:
 check_block_order input output = sexp_eqb (block_canon input) (block_canon output)
End

val goals = [
 ("insert_by_key_perm", ``!x l. PERM (x::l) (insert_by_key x l)``),
 ("sort_refs_perm", ``!l. PERM l (sort_refs l)``),
 ("check_block_order_sound", ``!input output. check_block_order input output = T ==>
    block_canon input = block_canon output /\
    !meaning:sexp -> 'a. (!x. meaning x = meaning (block_canon x)) ==>
      meaning input = meaning output``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "check_block_order_sound" then 1 else 0)
 then print ("BURI_GOAL ChezPrimBlocks." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezPrimBlocks." goals;
val _ = export_theory();
