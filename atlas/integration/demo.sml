val _ = save_thm ("generated_affine", prove(
 “∀x. sourceRun ^src x = SOME (VDone [] (Normal (VNum (NInt (3*x + 2))))) ∧
      targetRun ^dst x = sourceRun ^src x”,
 gen_tac >> EVAL_TAC));
