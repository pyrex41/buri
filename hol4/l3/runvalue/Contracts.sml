(* Only the signed word arithmetic. F selects addition, T subtraction. *)
Definition runValue021_def:
 runValue021 sub (x:word64) (y:word64) =
   if sub then word_asr x 2 - word_asr y 2 else word_asr x 2 + word_asr y 2
End

Definition runFits021_def:
 runFits021 (r:word64) <=> (r + 0x2000000000000000w) >>> 62 = 0w
End

val goals = [
 ("run_shift", “!x:word64. x && 3w = 0w ==>
    signed021 (word_asr x 2) = signed021 x / 4 /\
    4 * signed021 (word_asr x 2) = signed021 x”),
 ("run_exact", “!sub x y. x && 3w = 0w /\ y && 3w = 0w ==>
    let z = value021 sub (word_asr x 2) (word_asr y 2) in
    fit021 z /\ signed021 (runValue021 sub x y) = z /\
    z = value021 sub x y / 4 /\ 4 * z = value021 sub x y”),
 ("run_fit", “!sub x y. x && 3w = 0w /\ y && 3w = 0w ==>
    (runFits021 (runValue021 sub x y) <=> fit021 (value021 sub x y))”),
 ("run_value_witness", “!sub fits. ?x y.
    x && 3w = 0w /\ y && 3w = 0w /\
    (fit021 (value021 sub x y) <=> fits) /\
    (runFits021 (runValue021 sub x y) <=> fits)”)
];
