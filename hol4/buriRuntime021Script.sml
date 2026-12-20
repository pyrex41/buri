open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory
     wordsLib optionTheory;
val _ = new_theory "buriRuntime021";
val _ = numLib.prefer_num();

(* Tags *)
Definition tags021_tag3_def:
 tags021_tag3 (v:word64) = w2n (v && 7w)
End

Definition tags021_is_ptr_def:
 tags021_is_ptr (v:word64) <=>
   let t = tags021_tag3 v in
   t = 1 \/ t = 3 \/ t = 5 \/ t = 6
End

Definition tags021_ptr_def:
 tags021_ptr (v:word64) = v && ~~~7w
End

Definition tags021_tagged_def:
 tags021_tagged (addr:word64) (t:num) = addr || n2w t
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``tags021_is_ptr 1w /\ tags021_is_ptr 3w /\ tags021_is_ptr 5w /\ tags021_is_ptr 6w``,
 ``~tags021_is_ptr 0w /\ ~tags021_is_ptr 250w /\ ~tags021_is_ptr 4w /\ ~tags021_is_ptr 7w``,
 ``tags021_tagged 0xFFFFFFFFFFFFFFF8w 6 = 0xFFFFFFFFFFFFFFFEw /\
   tags021_ptr 0xFFFFFFFFFFFFFFFEw = 0xFFFFFFFFFFFFFFF8w``,
 ``tags021_ptr (tags021_tagged 9w 6) <> 9w /\
   ~tags021_is_ptr (tags021_tagged 9w 6)``
 ];

(* Headers *)
Definition headers021_limit_def:
 headers021_limit = (2 ** 56:num)
End
Definition headers021_header_def:
 headers021_header (ty:num) (sz:num) =
   (((n2w sz:word64) << 8) || ((n2w ty:word64) << 3) || 7w)
End
Definition headers021_is_header_def:
 headers021_is_header (h:word64) = ((h && 7w) = 7w)
End
Definition headers021_type_def:
 headers021_type (h:word64) = w2n ((h >>> 3) && 15w)
End
Definition headers021_shared_def:
 headers021_shared (h:word64) = ((h && (1w << 7)) <> 0w)
End
Definition headers021_size_def:
 headers021_size (h:word64) = w2n (h >>> 8)
End
Definition headers021_pack_def:
 headers021_pack ty sz shared =
   headers021_header ty sz || (if shared then (1w << 7) else 0w)
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``headers021_header 5 3 = 815w /\ headers021_type 815w = 5 /\ headers021_size 815w = 3``,
 ``headers021_pack 15 (headers021_limit - 1) T = 18446744073709551615w /\
    headers021_shared 18446744073709551615w /\
    headers021_size 18446744073709551615w = headers021_limit - 1``,
 ``headers021_header 2 headers021_limit = headers021_header 2 0 /\
    headers021_size (headers021_header 2 headers021_limit) <> headers021_limit``,
 ``~headers021_is_header 814w /\ headers021_shared (headers021_header 16 0) /\
    headers021_type (headers021_header 16 0) <> 16``
 ];

(* Sizes *)
Definition sizes021_floor_def:
 sizes021_floor (w:num) = if w < 2 then 2 else w
End

Definition sizes021_byte_words_def:
 sizes021_byte_words (n:num) = sizes021_floor (1 + (n + 7) DIV 8)
End

Definition sizes021_kind_def:
 sizes021_kind (h:word64) = (w2n h DIV 8) MOD 16
End

Definition sizes021_size_def:
 sizes021_size (h:word64) = w2n h DIV 256
End

Definition sizes021_obj_words_def:
 sizes021_obj_words (h:word64) =
   let k = sizes021_kind h in
   let n = sizes021_size h in
   if k = 1 \/ k = 2 then sizes021_byte_words n
   else if k = 3 then 4
   else if k = 4 then 2
   else if k = 5 then sizes021_floor (1 + n)
   else if k = 6 then 3 + n
   else if k = 7 then 4
   else if k = 8 then 10
   else if k = 9 \/ k = 10 then 3
   else if k = 11 then 5
   else 0
End

Definition sizes021_header_def:
 sizes021_header k n shared =
   (n2w (256 * n + (if shared then 128 else 0) + 8 * k + 7):word64)
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``sizes021_obj_words (15w:word64) = 2 /\ sizes021_obj_words (39w:word64) = 2``,
 ``sizes021_obj_words (2071w:word64) = 2 /\ sizes021_obj_words (2455w:word64) = 3``,
 ``sizes021_obj_words (sizes021_header 5 (2 ** 56 - 1) T) = 2 ** 56 /\
   sizes021_obj_words (sizes021_header 6 (2 ** 56 - 1) F) = 2 ** 56 + 2``,
 ``~(2 <= sizes021_obj_words (103w:word64)) /\ sizes021_obj_words (7w:word64) = 0``
 ];

(* Allocation *)
Definition allocation021_valid_def:
 allocation021_valid (hp:word64) (lim:word64) <=>
   0 < w2n hp /\ w2n hp MOD 8 = 0 /\ w2n lim MOD 8 = 0 /\
   w2n hp <= w2n lim /\ (w2n lim - w2n hp) DIV 8 < 2 ** 63
End

Definition allocation021_room_def:
 allocation021_room (hp:word64) (lim:word64) = w2n (lim - hp) DIV 8
End

Definition allocation021_bump_def:
 allocation021_bump (hp:word64) (n:num) = hp + n2w (8 * n)
End

Definition allocation021_run_def:
 allocation021_run hp lim (stress:num) (n:num) (ok,hp1,lim1) =
   let room = allocation021_room hp lim in
   if room < n \/ (stress <> 0 /\ room > stress) then
     if ok then (T,SOME hp1,allocation021_bump hp1 n,lim1)
     else (T,NONE,hp1,lim1)
   else (F,SOME hp,allocation021_bump hp n,lim)
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``allocation021_run 64w 96w 4 4 (F,8w,16w) = (F,SOME 64w,96w,96w)``,
 ``allocation021_run 64w 96w 3 1 (T,128w,152w) = (T,SOME 128w,136w,152w)``,
 ``allocation021_run 64w 96w 0 5 (F,256w,264w) = (T,NONE,256w,264w)``,
 ``~(allocation021_run 64w 96w 1 0 (F,128w,136w) = (F,SOME 64w,64w,96w))``
 ];

(* Roots *)
Definition roots021_capacity_def:
 roots021_capacity (cap:num) n =
   if n + 1 <= cap then cap else if cap = 0 then 64 else 2 * cap
End

Definition roots021_valid_def:
 roots021_valid (base:word64) cap n =
   (n <= cap /\ 8 * cap < 2 ** 64 /\ (cap = 0 \/ base <> 0w))
End

Definition roots021_push_def:
 roots021_push (base:word64) cap n (slots:num -> word64)
               (slot:word64) (grown:word64) =
   let dst = if n + 1 <= cap then base else grown in
   if dst = 0w then NONE
   else SOME (dst,roots021_capacity cap n,n + 1,
              (λi. if i = n then slot else slots i))
End

Definition roots021_pop_def:
 roots021_pop (base:word64) (cap:num) (n:num) (slots:num -> word64) (k:num) =
   (base,cap,(n + 2 ** 64 - k) MOD (2 ** 64),slots)
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``case roots021_push 0w 0 0 (λi. 0w) 16w 4096w of
     NONE => F | SOME (p,c,n,xs) => p = 4096w /\ c = 64 /\ n = 1 /\ xs 0 = 16w``,
 ``case roots021_push 1024w 64 64 (λi. 16w) 32w 4096w of
     NONE => F | SOME (p,c,n,xs) =>
       p = 4096w /\ c = 128 /\ n = 65 /\ xs 63 = 16w /\ xs 64 = 32w``,
 ``~IS_SOME (roots021_push 1024w 64 64 (λi. 16w) 32w 0w)``,
 ``case roots021_pop 1024w 64 1 (λi. 16w) 2 of
     (p,c,n,xs) => ~roots021_valid p c n``
 ];

(* The abstract push operation uses natural capacities. Doubling a full
   array of 2^60 entries would wrap the 64-bit allocation byte count. *)
val _ = if aconv (rhs (concl (EVAL
  “8 * roots021_capacity (2 ** 60) (2 ** 60) = 2 ** 64”))) boolSyntax.T
  then () else raise Fail "root byte boundary";

(* Copy *)
Definition copy021_ptr_def:
 copy021_ptr (v:word64) = v && (0xFFFFFFFFFFFFFFF8w:word64)
End
Definition copy021_tagged_def:
 copy021_tagged (v:word64) = MEM (v && 7w) [1w;3w;5w;6w]
End
Definition copy021_bounds_def:
 copy021_bounds (base:word64) count (prog:word64) bytes =
   (8 * count < 2 ** 64 /\ w2n base + 8 * count < 2 ** 64 /\
    bytes < 2 ** 64 /\ w2n prog + bytes <= 2 ** 64)
End
(* Routes 0 immediate, 1 program, 2 large, 3 forwarding hit, 4 forward_object. *)
Definition copy021_run_def:
 copy021_run v (base:word64) count (prog:word64) bytes (large:bool)
    (mem:word64 -> word64) (rp:word64 option) (rl:word64 option) (fw:word64 option) =
  if ~copy021_tagged v then (0,SOME v)
  else
    let p = copy021_ptr v in
    let outside = (w2n p < w2n base \/ w2n p >= w2n (base + n2w (8 * count))) in
    if outside /\ w2n (p - prog) < bytes then (1,rp)
    else if outside /\ ~large then (2,rl)
    else if mem p = 34w then (3,SOME (mem (p + 8w)))
    else (4,fw)
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``copy021_run 34w 64w 2 80w 16 F (λp. 34w) NONE NONE NONE = (0,SOME 34w)``,
 ``copy021_run 81w 64w 2 80w 16 T (λp. 34w) (SOME 81w) NONE NONE = (1,SOME 81w)``,
 ``copy021_run 75w 64w 2 80w 16 F (λp. if p = 72w then 34w else 131w)
       NONE NONE NONE = (3,SOME 131w)``,
 ``~(copy021_run 101w 64w 2 80w 16 T (λp. 7w) NONE (SOME 101w) (SOME 133w) =
      (2,SOME 101w)) /\
    copy021_run 101w 64w 2 80w 16 T (λp. 7w) NONE (SOME 101w) (SOME 133w) =
      (4,SOME 133w) /\
    copy021_run 101w 64w 2 80w 16 F (λp. 7w) NONE (SOME 101w) (SOME 133w) =
      (2,SOME 101w)``
 ];

(* Closure *)
Definition closure021_addr_def:
 closure021_addr (p:word64) (i:num) = p + n2w (8 * i)
End

Definition closure021_fits_def:
 closure021_fits (n:num) <=>
   n < 2 ** 56 /\ 3 + n < 2 ** 64 /\ 8 * (3 + n) < 2 ** 64
End

Definition closure021_block_def:
 closure021_block (p:word64) n <=>
   p <> 0w /\ (p && 7w) = 0w /\ w2n p + 8 * (3 + n) < 2 ** 64
End

Definition closure021_write_def:
 (closure021_write (p:word64) (i:num) ([]:word64 list) (h:word64 -> word64) = h) /\
 (closure021_write p i (v::vs) h =
   closure021_write p (SUC i) vs (λa. if a = closure021_addr p i then v else h a))
End

Definition closure021_make_def:
 closure021_make (alloc:num -> word64 option) (n:num) (entry:word64)
                 (code_post:word64) (caps_post:word64 list) (heap_post:word64 -> word64) =
   case alloc (3 + n) of
     NONE => ((26w:word64),heap_post)
   | SOME p =>
       let hdr = ((n2w n : word64) << 8) || (6w << 3) || 7w in
       (p || 5w,closure021_write p 0 (hdr::entry::code_post::TAKE n caps_post) heap_post)
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``(let (r,h) = closure021_make (λn. if n = 5 then SOME 4096w else NONE)
                       2 88w 81w [9w;17w;25w] (λa. 99w) in
      r = 4101w /\ h 4096w = 567w /\ h 4104w = 88w /\ h 4112w = 81w /\
      h 4120w = 9w /\ h 4128w = 17w /\ h 4136w = 99w)``,
 ``(let (r,h) = closure021_make (λn. SOME 256w) 0 88w 81w [] (λa. 99w) in
      r = 261w /\ h 256w = 55w /\ h 272w = 81w /\ h 280w = 99w)``,
 ``(let (r,h) = closure021_make (λn. NONE) 2 88w 81w [] (λa. 99w) in
      r = 26w /\ (r && 7w) <> 5w /\ h 256w = 99w)``,
 ``~closure021_fits (2 ** 56) /\ ~closure021_block 4097w 2 /\
   ~closure021_block 0xfffffffffffffff8w 0``
 ];

(* Exception *)
Definition exception021_words_def:
 exception021_words exc = if exc then (3:num) else 2
End

Definition exception021_capacity_def:
 exception021_capacity (roots:word64 list) <=>
   8 * (LENGTH roots + 2) < 2 ** 64
End

Definition exception021_block_def:
 exception021_block exc (p:word64) <=>
   p <> 0w /\ (p && 7w) = 0w /\
   w2n p + 8 * exception021_words exc < 2 ** 64
End

Definition exception021_finish_def:
 exception021_finish exc (p:word64) (slots:word64 list) =
   let n = LENGTH slots - 2 in
   let remaining = TAKE n slots in
   if p = 0w then (((3w:word64) << 3) || 2w, remaining, [])
   else
     let first = EL n slots in
     let second = EL (n + 1) slots in
     if exc then
       (p || 1w, remaining,
        [(p,((9w:word64) << 3) || 7w); (p + 8w,first); (p + 16w,second)])
     else (p || 3w, remaining, [(p,first); (p + 8w,second)])
End

Definition exception021_make_def:
 exception021_make exc
   (alloc:num -> word64 list -> word64 # word64 list) roots x y =
   let pushed = (roots ++ [x]) ++ [y] in
   let reply = alloc (exception021_words exc) pushed in
   exception021_finish exc (FST reply) (SND reply)
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 ``exception021_make T
     (\n rs. if n = 3 /\ rs = [9w;17w;25w] then (64w,[41w;49w;57w]) else (0w,[]))
     [9w] 17w 25w = (65w,[41w],[(64w,79w);(72w,49w);(80w,57w)])``,
 ``exception021_make F
     (\n rs. if n = 2 /\ rs = [17w;25w] then (64w,[49w;57w]) else (0w,[]))
     [] 17w 25w = (67w,[],[(64w,49w);(72w,57w)])``,
 ``exception021_make T (\n rs. (0w,[41w;49w;57w])) [9w] 17w 25w = (26w,[41w],[])``,
 ``exception021_make F (\n rs. (64w,[49w;57w])) [] 17w 25w <>
     (67w,[],[(64w,17w);(72w,25w)])``
 ];

val _ = export_theory();
