open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     buriJitEntry021Theory;
val _ = new_theory "buriJitEntryObligations";

(* loader.c stores the ordinary arity in the low half. A leading OP_ENTRY
   supplies the upper half. The byte-count and frame premises belong to
   the loader, not to arbitrary word inputs of the emitter. *)
Definition packed021_def:
 packed021 a b = ((n2w a : word64) || (n2w b << 32))
End

(* These are local word-level claims. Successful memory reads, well-tagged
   objects and reachability require separate refinement obligations. *)
val goals = [
 ("ordinary", “!v h a n. (v && 7w = 5w) /\ (h && 255w = 55w) /\
     a < 256 /\ 0 < n /\ n < 256 ==>
     (fallthrough021 v h (packed021 a 0) (n2w n) <=> a = n)”),
 ("alternate", “!v h a b n. (v && 7w = 5w) /\ (h && 255w = 55w) /\
     a < b /\ b < 256 /\ n < 256 ==>
     (fallthrough021 v h (packed021 a b) (n2w n) <=> b = n)”),
 ("zero_count", “!v h a. (v && 7w = 5w) /\ (h && 255w = 55w) /\
     a < 256 ==> fallthrough021 v h (packed021 a 0) 0w”),
 ("foreign", “!v w a n. (v && 7w = 5w) /\ a < 2 ** 56 /\ n < 256 ==>
     (fallthrough021 v ((n2w a << 8) || 63w) w (n2w n) <=> a = n)”),
 ("other_tag", “!v h w n. (v && 7w) <> 5w ==> ~fallthrough021 v h w n”),
 ("ordinary_witness", “?v h a n. (v && 7w = 5w) /\ (h && 255w = 55w) /\
     0 < n /\ n < 256 /\ a = n /\ fallthrough021 v h (packed021 a 0) (n2w n)”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_RELEASE_GOAL Entry021." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "Entry021." goals;
val _ = export_theory();
