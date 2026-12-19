open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory;
val _ = new_theory "buriJitBytecode";

(* Historical model, rocq/JitBytecode.v. Only the symbol-codec and tree
   definitions are here. No claim about a runtime, bytecode execution or ABI. *)
Datatype:
 positive = XH | XO positive | XI positive
End
Datatype:
 binary_nat = NZero | NPos positive
End
Definition inc_def:
 (inc XH = XO XH) /\ (inc (XO p) = XI p) /\ (inc (XI p) = XO (inc p))
End
Definition succ_pos_def:
 (succ_pos NZero = XH) /\ (succ_pos (NPos p) = inc p)
End
Definition twice_minus_one_def:
 (twice_minus_one XH = XH) /\
 (twice_minus_one (XO p) = XI (twice_minus_one p)) /\
 (twice_minus_one (XI p) = XI (XO p))
End
Definition pred_N_def:
 (pred_N XH = NZero) /\
 (pred_N (XO p) = NPos (twice_minus_one p)) /\
 (pred_N (XI p) = NPos (XO p))
End
Datatype:
 trie = Leaf | Node trie ('a option) trie
End
Definition tget_def:
 (tget k Leaf = NONE) /\
 (tget XH (Node l v r) = v) /\
 (tget (XO k) (Node l v r) = tget k l) /\
 (tget (XI k) (Node l v r) = tget k r)
End
Definition tset_def:
 (tset XH x Leaf = Node Leaf (SOME x) Leaf) /\
 (tset (XO k) x Leaf = Node (tset k x Leaf) NONE Leaf) /\
 (tset (XI k) x Leaf = Node Leaf NONE (tset k x Leaf)) /\
 (tset XH x (Node l v r) = Node l (SOME x) r) /\
 (tset (XO k) x (Node l v r) = Node (tset k x l) v r) /\
 (tset (XI k) x (Node l v r) = Node l v (tset k x r))
End
Definition sym_push_def:
 (sym_push XH acc = XO acc) /\
 (sym_push (XO q) acc = XI (XO (sym_push q acc))) /\
 (sym_push (XI q) acc = XI (XI (sym_push q acc)))
End
Definition sym_of_text_def:
 sym_of_text s = FOLDR (\n acc. sym_push (succ_pos n) acc) XH s
End
Definition text_of_sym_go_def:
 (text_of_sym_go XH k = []) /\
 (text_of_sym_go (XO r) k = pred_N (k XH) :: text_of_sym_go r (\x. x)) /\
 (text_of_sym_go (XI (XO r)) k = text_of_sym_go r (\x. k (XO x))) /\
 (text_of_sym_go (XI (XI r)) k = text_of_sym_go r (\x. k (XI x))) /\
 (text_of_sym_go (XI XH) k = [])
End
Definition text_of_sym_def:
 text_of_sym p = text_of_sym_go p (\x. x)
End
Definition text_eqb_def:
 (text_eqb ([]:binary_nat list) [] = T) /\
 (text_eqb (x::xs) (y::ys) = (x = y /\ text_eqb xs ys)) /\
 (text_eqb _ _ = F)
End
val goals = [
 ("text_of_sym_go_push", ``!q acc k. text_of_sym_go (sym_push q acc) k =
    pred_N (k q) :: text_of_sym_go acc (\x. x)``),
 ("text_of_sym_of_text", ``!s. text_of_sym (sym_of_text s) = s``),
 ("sym_of_text_inj", ``!s1 s2. sym_of_text s1 = sym_of_text s2 ==> s1 = s2``),
 ("text_eqb_true_iff", ``!a b. text_eqb a b = T <=> a = b``),
 ("sym_of_text_eqb", ``!a b. (sym_of_text a = sym_of_text b) = text_eqb a b``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL JitBytecode.JitBytecode." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "JitBytecode.JitBytecode." goals;
val _ = export_theory();
