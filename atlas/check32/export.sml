val exports32=[
 ("walk_simulation",GEN_ALL walkSim),("recover_tape",GEN_ALL recover32),
 ("automatic_sound",autoSound),("automatic_complete",autoFull),
 ("structural_equivalence",logical32),
 ("arbitrary_graph_alignment",align32),
 ("check_characterization",characterization32),
 ("clocked_check_sound",execSound),("clocked_check_complete",execFull),
 ("clocked_equivalence",equivalence),
 ("row_replay",GEN_ALL rowEq),("rows_replay",GEN_ALL rowsEq),
 ("verifier_exact",verifyEq),("verifier_equivalence",verifySpec),
 ("verifier_closedBound",verifySound),("driver_has_witness",verifyGenerated)];
val _=app (fn (name,th)=>if null(hyp th) andalso null(free_vars(concl th)) andalso
  (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
 then ignore(save_thm(name,th)) else raise Fail name) exports32;
val _=export_theory();
