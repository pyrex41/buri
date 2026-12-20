open HolKernel Parse boolLib bossLib arithmeticTheory listTheory
     optionTheory buriJitInline021Theory;
val _ = new_theory "buriJitSweep021";

(* track.h:63-84, heap.c:1207-1212, jit.c:4782-4816.
   Each projected patch has a native owner id. Retired owners leave the
   active projection even when profiling retains their storage. A forwarded
   owner keeps its identity here. No claim about pointer relocation, GC
   reachability, actual memory exhaustion or concurrent mutation.
   Assume stable, distinct owner ids and a complete, exact list of
   owners retired during the failed allocation.
   NONE means stop_tracking does not attempt this allocation. *)
Definition failedTracking021_def:
  failedTracking021 cell (old:num option) (tracks:num list)
                    (retired:num list) (patches:(num # site021) list) =
    if MEM cell tracks /\ EXISTS (λk. k <> cell) tracks then
      SOME (F,old,tracks,FILTER (λp. ~MEM (FST p) retired) patches)
    else NONE
End

val cases = [
 ("no_other_cell", “failedTracking021 1 NONE [1] [7] [] = NONE”),
 ("not_tracked", “failedTracking021 1 NONE [2] [7] [] = NONE”),
 ("no_retirement", “failedTracking021 1 (SOME 3) [2;1] []
    [(7,InlineSite 1 T T F)] =
    SOME (F,SOME 3,[2;1],[(7,InlineSite 1 T T F)])”),
 ("shared_owner", “failedTracking021 1 (SOME 3) [2;1] [7]
    [(8,InlineSite 1 T T F); (7,InlineSite 1 T T F);
     (7,InlineSite 257 F F T); (7,InlineSite 257 T F T); (9,InlineSite 257 T F T)] =
    SOME (F,SOME 3,[2;1],[(8,InlineSite 1 T T F); (9,InlineSite 257 T F T)])”),
 ("projection_differs", “failedTracking021 1 (SOME 3) [2;1] [7]
    [(7,InlineSite 1 T T F)] = SOME (F,SOME 3,[2;1],[]) /\
    defineInline021 1 (SOME 3) NONE [2;1] F [InlineSite 1 T T F] =
    (F,SOME 3,[2;1],[InlineSite 1 T T F])”)
];
val _ = List.app (fn (id,tm) =>
 let val th = EVAL tm in
   if null (hyp th) andalso aconv (lhs (concl th)) tm andalso
      aconv (rhs (concl th)) T then print ("BURI_SWEEP_GROUND " ^ id ^ "\n")
   else (print_thm th; raise Fail id)
 end) cases;
val _ = export_theory();
