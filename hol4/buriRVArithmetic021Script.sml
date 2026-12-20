open HolKernel Parse boolLib bossLib wordsTheory wordsLib integerTheory
     intLib listTheory optionTheory buriRVEntryStepTheory;
val _ = new_theory "buriRVArithmetic021";

(* Relative instruction PCs and words, starting with the tag check.
   Fetch, the preceding loads and the code at the exits are separate. *)
Definition arith021_def:
 arith021 sub : (word64 # word32) list =
   [(0w,0x00b56633w);(4w,0x00367293w);(8w,0x02029463w);
    (12w,0x00b542b3w)] ++
   (if sub then [(16w,0x00b53e33w);(20w,0x8d0dw)]
    else [(16w,0x952ew);(18w,0x00b53e33w)]) ++
   [(22w,0x00554333w);(26w,0x03f35313w);(30w,0x01c34e33w);
    (34w,0x000e1763w)]
End

(* Stop when execution leaves the supplied straight-line segment. *)
Definition run021_def:
 (run021 [] pc regs = SOME (pc,regs)) /\
 (run021 ((addr,ins)::rest) pc regs =
   if addr <> pc then SOME (pc,regs) else
   case rv_step (λ_. NONE) ins pc regs of
     NONE => NONE
   | SOME (pc',regs') => run021 rest pc' regs')
End

Definition signed021_def:
 signed021 (x:word64) : int =
    if word_bit 63 x then &(w2n x) - 18446744073709551616 else &(w2n x)
End

Definition inputs021_def:
 inputs021 (x:word64) (y:word64) (i:num) =
    if i = 10 then x else if i = 11 then y else 0w
End

Definition contract021_def:
 contract021 sub regs <=>
   let x = regs 10; y = regs 11;
       z = if sub then signed021 x - signed021 y else signed021 x + signed021 y
   in case run021 (arith021 sub) 0w regs of
        NONE => F
      | SOME (pc,post) =>
        if x && 3w <> 0w \/ y && 3w <> 0w then pc = 48w /\ post 10 = x
        else if -9223372036854775808 <= z /\ z < 9223372036854775808
             then pc = 38w /\ signed021 (post 10) = z /\ post 10 && 3w = 0w
             else pc = 48w
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
   then () else raise Fail (term_to_string tm)) [
 “contract021 F (inputs021 28w 8w)”,
 “contract021 T (inputs021 28w 8w)”,
 “contract021 F (inputs021 0x7ffffffffffffffcw 4w)”,
 “contract021 T (inputs021 0x8000000000000000w 4w)”,
 “contract021 F (inputs021 5w 0w)”,
 “contract021 T (inputs021 0w 5w)”];
val _ = export_theory();
