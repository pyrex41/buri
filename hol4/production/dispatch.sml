val _ = solve "sealed_stable" (rw[dispatch021_def,resolve021_def]);
val _ = solve "sealed_late_bind" (rw[dispatch021_def,resolve021_def]);
val _ = solve "sealed_missing" (rw[dispatch021_def,resolve021_def]);
val _ = solve "mutable_current" (rw[dispatch021_def]);
val _ = solve "inline_other_cell" (rw[writeSite021_def]);
val _ = solve "inline_restore_twice" (simp[writeSite021_def]);
(* Projected failure only. This definition omits collection effects. *)
val _ = solve "inline_alloc_failure" (rw[defineInline021_def]);
