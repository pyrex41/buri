val exports31=[
 ("self_accepted",accepted31), ("self_admitted",admitted31),
 ("self_static_input",sameInput31), ("self_execution",machine31),
 ("driver_bundle_execution",driver31),
 ("specialized_bundle_execution",compiler31),
 ("unique_returned_artifacts",unique31),
 ("exact_certified_production",exact31),
 ("second_all_data",produceAll),
 ("self_residual_disjoint",disjoint31),
 ("old_second_false",false31), ("old_third_false",false32),
 ("futamura_second",second31), ("futamura_third",third31),
 ("three_projections",chain31)];
val _=app (fn (name,th)=>ignore(save_thm(name,closed th))) exports31;
val _=export_theory();
