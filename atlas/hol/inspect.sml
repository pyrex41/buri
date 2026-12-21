load "AtlasReplayTheory";
val ths = map #1 (DB.theorems "AtlasReplay");
val _ = print ("Replay theorem count "^Int.toString(length ths)^"\n");
val _ = print ("Local axioms "^Int.toString(length(DB.axioms "Specialize") + length(DB.axioms "AtlasReplay"))^"\n");
val _ = print_thm SpecializeTheory.specialization_sound;
val _ = print_thm AtlasReplayTheory.fast_1_sound;
val _ = print ("Projection bundles "^Int.toString(length(List.filter (fn n=>String.isSuffix "_projections" n) ths))^"\n");
