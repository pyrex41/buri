open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory;
val _ = new_theory "buriJitInline021";

(* jit.c:2922-44,4116-20,4206-11. Constant symbol and constant body
   specialization only. NONE groups nonclosures (including foreign).
   SOME code abstracts valid closure reads. inlineOf maps code identities
   to CODE_INLINE value identities. Assume stable code contents. *)
Datatype:
  guard021 = DirectMiss | TestEachTime | PatchableNop
End

Definition matchesInline021_def:
  matchesInline021 (inlineOf:num -> num) f body <=>
    case f of NONE => F | SOME code => inlineOf code = body
End

Definition emitGuard021_def:
  emitGuard021 patchable inlineOf f body =
    if ~matchesInline021 inlineOf f body then DirectMiss
    else if patchable then PatchableNop else TestEachTime
End

(* jit.c:99-119,282-344,354-377. Project the selected bucket
   (cell MOD 256) to disjoint inline sites, retaining detached records
   to observe their live instructions. Booleans indicate jumps to the
   slow guard rather than nops. List order follows next, which survives
   remove_link. Assume successful installation, writes and cache flush.
   No encoding, self jump, pointer, cache reload or native execution model. *)
Datatype:
  site021 = InlineSite num bool bool bool
End

Definition writeSite021_def:
  writeSite021 cell reversible (InlineSite key linked live saved) =
    if linked /\ key = cell then
      InlineSite key reversible saved (if reversible then live else saved)
    else InlineSite key linked live saved
End

(* track.h:1-6,39-85 and program.c:416-425, JIT present.
   tracks lists distinct tracked cell ids (empty for runner).
   allocOK is the outcome if list allocation is required. Result is
   success, projected cell binding, tracked ids and projected sites.
   Omit wrapper entries, roots, global list representation, sealed slot
   bookkeeping and allocator effects. *)
Definition defineInline021_def:
  defineInline021 cell (old:num option) fresh tracks allocOK sites =
    let tracked = MEM cell tracks in
    let rest = FILTER (λk. k <> cell) tracks in
    if tracked /\ rest <> [] /\ ~allocOK then (F,old,tracks,sites)
    else
      let restored = if tracked then MAP (writeSite021 cell T) sites else sites in
      let same = ((old <> NONE) ∧ (old = fresh)) in
      (T,fresh,rest,if same then restored else MAP (writeSite021 cell F) restored)
End

val cases = [
 ("body_match", “emitGuard021 T (λ_. 8) (SOME 1) 8 = PatchableNop”),
 ("body_miss", “emitGuard021 T (λ_. 8) (SOME 1) 7 = DirectMiss”),
 ("portable", “emitGuard021 F (λ_. 8) (SOME 1) 8 = TestEachTime /\
                ~matchesInline021 (λ_. 8) NONE 8”),
 ("same_code", “defineInline021 1 (SOME 3) (SOME 3) [] F [InlineSite 1 T F T] =
                  (T,SOME 3,[],[InlineSite 1 T F T])”),
 ("different_code_same_body", “matchesInline021 (λ_. 8) (SOME 3) 8 /\
     matchesInline021 (λ_. 8) (SOME 4) 8 /\
     defineInline021 1 (SOME 3) (SOME 4) [] T
       [InlineSite 1 T F T; InlineSite 257 T F T; InlineSite 1 T F T] =
       (T,SOME 4,[],[InlineSite 1 F T T; InlineSite 257 T F T; InlineSite 1 F T T])”),
 ("untrack_first", “defineInline021 1 (SOME 3) (SOME 3) [1] F [InlineSite 1 T T F] =
       (T,SOME 3,[],[InlineSite 1 T F T])”),
 ("untrack_retire", “defineInline021 1 (SOME 3) NONE [2;1] T
       [InlineSite 1 T T F; InlineSite 1 F T T] =
       (T,NONE,[2],[InlineSite 1 F T T; InlineSite 1 F T T])”),
 ("allocation_failure", “defineInline021 1 (SOME 3) NONE [2;1] F [InlineSite 1 T T F] =
       (F,SOME 3,[2;1],[InlineSite 1 T T F])”)
];
val _ = List.app (fn (id,tm) =>
 let val th = EVAL tm in
   if null (hyp th) andalso aconv (lhs (concl th)) tm andalso
      aconv (rhs (concl th)) T then print ("BURI_INLINE_GROUND " ^ id ^ "\n")
   else (print_thm th; raise Fail id)
 end) cases;
val _ = export_theory();
