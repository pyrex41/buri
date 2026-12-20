open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory wordsLib
     buriJitEntry021Theory listTheory optionTheory alistTheory
     buriJitInline021Theory buriJitSealed021Theory buriJitFormat8Theory
     buriRVArithmetic021Theory buriRVFunction021Theory buriRuntime021Theory;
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
 ("layout_copy_tags", “!v. (copy021_tagged v <=> tags021_is_ptr v) /\
     copy021_ptr v = tags021_ptr v”),
 ("layout_object_header", “(!h. sizes021_kind h = headers021_type h /\
     sizes021_size h = headers021_size h) /\
     (!k n shared. k < 16 ==>
       sizes021_header k n shared = headers021_pack k n shared)”),
 ("roots_growth_boundary", “!base cap n k.
     roots021_valid base cap n /\ k <= n ==>
     ((8 * roots021_capacity cap (n - k) < 2 ** 64) <=>
       k > 0 \/ n < cap \/ cap < 2 ** 60)”),

 ("tags_classification_and_decomposition", ``!v:word64.
    tags021_tag3 v = w2n v MOD 8 /\
    (tags021_is_ptr v <=> MEM (w2n v MOD 8) [1;3;5;6]) /\
    w2n (tags021_ptr v) = 8 * (w2n v DIV 8) /\
    tags021_tagged (tags021_ptr v) (tags021_tag3 v) = v``),
 ("tags_aligned_roundtrip", ``!(addr:word64) (t:num). t < 8 ==>
    (tags021_ptr (tags021_tagged addr t) = addr <=> w2n addr MOD 8 = 0) /\
    (w2n addr MOD 8 = 0 ==>
       w2n addr + t < 2 ** 64 /\
       w2n (tags021_tagged addr t) = w2n addr + t /\
       tags021_tag3 (tags021_tagged addr t) = t /\
       (tags021_is_ptr (tags021_tagged addr t) <=> MEM t [1;3;5;6]))``),
 ("headers_extract", ``!ty sz shared. ty < 16 ==>
    let h = headers021_pack ty sz shared in
      headers021_is_header h /\
      headers021_type h = ty /\
      (headers021_shared h = shared) /\
      headers021_size h = sz MOD headers021_limit /\
      ((headers021_size h = sz) <=> sz < headers021_limit)``),
 ("headers_unique_encoding", ``!h ty sz shared.
    ty < 16 /\ sz < headers021_limit ==>
    ((headers021_pack ty sz shared = h) <=>
     (headers021_is_header h /\ headers021_type h = ty /\
      headers021_size h = sz /\ (headers021_shared h = shared)))``),
 ("sizes_payload_minimal", ``!k n shared.
    (k = 1 \/ k = 2 \/ k = 5) /\ n < 2 ** 56 /\ n + 7 < 2 ** 64 ==>
    let w = sizes021_obj_words (sizes021_header k n shared) in
    let unitBytes = if k = 5 then 8 else 1 in
    !m:num. w <= m <=> 2 <= m /\ n * unitBytes <= 8 * (m - 1)``),
 ("sizes_extent_supported", ``!h:word64.
    let k = sizes021_kind h in
    let n = sizes021_size h in
    let w = sizes021_obj_words h in
    n < 2 ** 56 /\ n + 7 < 2 ** 64 /\
    ((1 <= k /\ k <= 11) <=> 2 <= w /\ 8 * w < 2 ** 64) /\
    ((k = 0 \/ 12 <= k) <=> w = 0) /\
    (k = 6 ==> w = n + 3) /\
    (k = 3 \/ k = 7 ==> w = 4) /\
    (k = 4 ==> w = 2) /\ (k = 8 ==> w = 10) /\
    (k = 9 \/ k = 10 ==> w = 3) /\ (k = 11 ==> w = 5)``),
 ("allocation_fast_interval", ``!hp lim stress n slow.
   allocation021_valid hp lim /\ stress < 2 ** 64 /\ n < 2 ** 64 /\
   8 * n <= w2n lim - w2n hp /\
   (stress = 0 \/ w2n lim - w2n hp <= 8 * stress) ==>
   ?next. allocation021_run hp lim stress n slow = (F,SOME hp,next,lim) /\
          allocation021_valid next lim /\ w2n next = w2n hp + 8 * n /\
          allocation021_room next lim + n = allocation021_room hp lim /\
          (!i. i < n ==> w2n (allocation021_bump hp i) = w2n hp + 8 * i /\
                         w2n (allocation021_bump hp i) + 8 <= w2n next)``),
 ("allocation_slow_outcome", ``!hp lim stress n ok hp1 lim1.
   allocation021_valid hp lim /\ stress < 2 ** 64 /\ n < 2 ** 64 /\
   (ok ==> allocation021_valid hp1 lim1 /\ 8 * n <= w2n lim1 - w2n hp1) ==>
   ((w2n lim - w2n hp < 8 * n \/ (0 < stress /\ 8 * stress < w2n lim - w2n hp)) <=>
    (if ok then
       (?next. allocation021_run hp lim stress n (ok,hp1,lim1) = (T,SOME hp1,next,lim1) /\
               allocation021_valid next lim1 /\ w2n next = w2n hp1 + 8 * n /\
               allocation021_room next lim1 + n = allocation021_room hp1 lim1)
     else allocation021_run hp lim stress n (ok,hp1,lim1) = (T,NONE,hp1,lim1)))``),
 ("roots_push_growth_or_fatal",
  ``!base cap n slots slot grown.
    roots021_valid base cap n ==> n + 1 < 2 ** 64 ==>
    8 * roots021_capacity cap n < 2 ** 64 ==>
    ((roots021_push base cap n slots slot grown = NONE <=>
      n = cap /\ grown = 0w) /\
     (!dst size count entries.
       roots021_push base cap n slots slot grown = SOME (dst,size,count,entries) ==>
       roots021_valid dst size count /\ count = n + 1 /\ entries n = slot /\
       (if n < cap then dst = base /\ size = cap
        else dst = grown /\ size = (if cap = 0 then 64 else 2 * cap)) /\
       (!i. i < n ==> entries i = slots i)))``),
 ("roots_pop_preserves_prefix",
  ``!base cap n slots k.
    roots021_valid base cap n ==> k <= n ==>
    roots021_pop base cap n slots k = (base,cap,n - k,slots) /\
    roots021_valid base cap (n - k) /\
    (!slot grown dst size count entries.
      roots021_push base cap (n - k) slots slot grown = SOME (dst,size,count,entries) ==>
      count = n - k + 1 /\ entries (n - k) = slot /\
      (k > 0 ==> dst = base /\ size = cap) /\
      (!i. i < n - k ==> entries i = slots i))``),
 ("copy_stationary_routes", ``!v base count prog bytes large mem rp rl fw.
    copy021_bounds base count prog bytes ==>
    let a = 8 * (w2n v DIV 8) in
    let immediate = (~MEM (w2n v MOD 8) [1;3;5;6]) in
    let outside = (a < w2n base \/ w2n base + 8 * count <= a) in
    let program = (w2n prog <= a /\ a < w2n prog + bytes) in
    immediate \/ (outside /\ (program \/ ~large)) ==>
    copy021_run v base count prog bytes large mem rp rl fw =
      (if immediate then (0,SOME v) else if program then (1,rp) else (2,rl))``),
 ("copy_forwarding_routes", ``!v base count prog bytes large mem rp rl fw.
    copy021_bounds base count prog bytes /\ MEM (w2n v MOD 8) [1;3;5;6] ==>
    let a = 8 * (w2n v DIV 8) in
    a + 8 < 2 ** 64 /\
    ((w2n base <= a /\ a < w2n base + 8 * count) \/
     (large /\ (a < w2n prog \/ w2n prog + bytes <= a))) ==>
    copy021_run v base count prog bytes large mem rp rl fw =
      (if mem (n2w a) = 34w then (3,SOME (mem (n2w (a + 8)))) else (4,fw))``),
 ("closure_layout_and_captures", ``!alloc n entry code_post caps_post heap_post p result h.
   closure021_fits n /\ n <= LENGTH caps_post /\ alloc (3 + n) = SOME p /\
   closure021_block p n /\
   closure021_make alloc n entry code_post caps_post heap_post = (result,h) ==>
   result = p + 5w /\ (result && 7w) = 5w /\ (result && ~~~7w) = p /\
   (h p && 255w) = 55w /\ w2n (h p >>> 8) = n /\
   h (p + 8w) = entry /\ h (p + 16w) = code_post /\
   (!i. i < n ==> h (p + n2w (24 + 8 * i)) = EL i caps_post)``),
 ("closure_failure_and_frame", ``!alloc n entry code_post caps_post heap_post result h.
   closure021_fits n /\
   (!p. alloc (3 + n) = SOME p ==> closure021_block p n /\ n <= LENGTH caps_post) /\
   closure021_make alloc n entry code_post caps_post heap_post = (result,h) ==>
   ((result = 26w) <=> (alloc (3 + n) = NONE)) /\
   (result = 26w ==> h = heap_post) /\
   (!p a. alloc (3 + n) = SOME p /\
          (w2n a < w2n p \/ w2n p + 8 * (3 + n) <= w2n a) ==>
          h a = heap_post a)``),
 ("exception_success", ``!exc alloc roots x y p post x1 y1.
   exception021_capacity roots /\ exception021_block exc p /\
   LENGTH post = LENGTH roots /\
   alloc (if exc then 3 else 2) (roots ++ [x;y]) = (p,post ++ [x1;y1]) ==>
   let result = exception021_make exc alloc roots x y in
     result = (p + (if exc then 1w else 3w), post,
       if exc then [(p,79w); (p + 8w,x1); (p + 16w,y1)]
       else [(p,x1); (p + 8w,y1)]) /\
     (FST result && 7w) = (if exc then 1w else 3w) /\
     (FST result && ~~~7w) = p /\ FST result <> 26w``),
 ("exception_null", ``!exc alloc roots x y post x1 y1.
   exception021_capacity roots /\ LENGTH post = LENGTH roots /\
   alloc (if exc then 3 else 2) (roots ++ [x;y]) = (0w,post ++ [x1;y1]) ==>
   exception021_make exc alloc roots x y = (26w,post,[])``),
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
