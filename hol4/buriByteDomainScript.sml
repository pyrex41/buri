open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriWireTheory buriEncoderTheory;
val _ = new_theory "buriByteDomain";
(* Match Init.Nat.div2 in the pinned 8.18 source. *)
Definition nat_div2_def:
 (nat_div2 0 = (0:num)) /\
 (nat_div2 (SUC 0) = 0) /\
 (nat_div2 (SUC (SUC n)) = SUC (nat_div2 n))
End
Definition calls_def:
 (calls (n:num) 0 = [(n,0)]) /\
 (calls n (SUC k) = (n,SUC k)::calls (nat_div2 n) k)
End
val goals = [
 ("ByteDomain.calls_bounded", ``!count n bound. n < bound ==>
   EVERY (\p. FST p < bound /\ SND p <= count) (calls n count)``),
 ("ByteDomain.string_byte_domain", ``!c.
   EVERY (\p. FST p < 256 /\ SND p <= 8) (calls (octet c) 8)``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL ByteDomain." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "ByteDomain." goals;
val _ = export_theory();
