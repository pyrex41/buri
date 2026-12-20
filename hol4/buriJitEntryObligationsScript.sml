open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     buriJitEntry021Theory listTheory optionTheory alistTheory
     buriJitInline021Theory buriJitSealed021Theory buriJitFormat8Theory
     buriRVArithmetic021Theory buriRVFunction021Theory;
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
 ("path_witness", “!path sub. ?mem regs y ret. exercises021 path sub mem regs y ret”),
 ("register_materialization", “!n mem pc regs.
     agrees021 (follow021 n mem pc regs) (direct021 n mem pc regs)”),
 ("arity_exit", “!sub mem regs. regs 12 <> 2w ==> arity_exit021 sub mem regs”),
 ("function_add", “!mem regs y ret. frame021 mem regs y ret ==>
     function021 F mem regs y ret”),
 ("function_sub", “!mem regs y ret. frame021 mem regs y ret ==>
     function021 T mem regs y ret”),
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
 ("other_header", “!v h w n. h && 255w <> 55w /\ h && 255w <> 63w ==>
     ~fallthrough021 v h w n”),
 ("arith_add", “!regs. contract021 F regs”),
 ("arith_sub", “!regs. contract021 T regs”),
 ("format8_injective", “!x y. x < 2 ** 32 /\ y < 2 ** 32 ==>
     (fmt8_word x = fmt8_word y <=> x = y)”),
 ("format8_bytes", “!x. x < 2 ** 32 ==>
     0 < LENGTH (fmt8_word x) /\ LENGTH (fmt8_word x) <= 5 /\
     EVERY (λb. b < 256) (fmt8_word x)”),
 ("sealed_stable", “!cells idx pool proc.
     idx < LENGTH pool /\ EL idx pool = Bound021 proc ==>
     dispatch021 cells (Sealed021 idx) pool = (Ready021 proc,pool)”),
 ("sealed_late_bind", “!cells idx pool sym proc.
     idx < LENGTH pool /\ EL idx pool = Waiting021 sym /\ cells sym = SOME proc ==>
     dispatch021 cells (Sealed021 idx) pool =
       (Ready021 proc,LUPDATE (Bound021 proc) idx pool)”),
 ("sealed_missing", “!cells idx pool sym.
     idx < LENGTH pool /\ EL idx pool = Waiting021 sym /\ cells sym = NONE ==>
     dispatch021 cells (Sealed021 idx) pool = (Undefined021 sym,pool)”),
 ("mutable_current", “!cells pool sym proc. cells sym = SOME proc ==>
     dispatch021 cells (Mutable021 sym) pool = (Ready021 proc,pool)”),
 ("inline_other_cell", “!cell key linked live saved reversible.
     key <> cell ==> writeSite021 cell reversible (InlineSite key linked live saved) =
       InlineSite key linked live saved”),
 ("inline_restore_twice", “!cell live saved.
     writeSite021 cell T (writeSite021 cell T (InlineSite cell T live saved)) =
       InlineSite cell T live saved”),
 ("inline_alloc_failure", “!cell old fresh tracks sites.
     MEM cell tracks /\ FILTER (λk. k <> cell) tracks <> [] ==>
     defineInline021 cell old fresh tracks F sites = (F,old,tracks,sites)”),
 ("ordinary_witness", “?v h a n. (v && 7w = 5w) /\ (h && 255w = 55w) /\
     0 < n /\ n < 256 /\ a = n /\ fallthrough021 v h (packed021 a 0) (n2w n)”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_RELEASE_GOAL Entry021." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "Entry021." goals;
val _ = export_theory();
