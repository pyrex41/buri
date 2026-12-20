(* Disjoint eight-byte writes commute for both memory representations. *)
val allocatorGuard_update_commute021 = prove(
 “!f a x b y. a <> b ==> (a =+ x) ((b =+ y) f) = (b =+ y) ((a =+ x) f)”,
 rw [FUN_EQ_THM,combinTheory.UPDATE_def] >> metis_tac []);
val allocatorGuard_add_zero021 = prove(
 “!a:word64. a + 0w = a”, blastLib.BBLAST_TAC);
val allocatorGuard_n2w_zero021 = prove(
 “!a:word64. a + n2w 0 = a”,
 simp [allocatorGuard_add_zero021,EVAL “n2w 0:word64”]);
val allocatorGuard_neq_sym021 = prove(
 “!a b. a <> b ==> b <> a”, metis_tac []);
val allocatorGuard_storeLE_outside021 = prove(
 “!put m (a:word64) (v:word64) (p:word64).
    (!i. i < 8 ==> p <> a + n2w i) ==>
    storeLE021 put m a v p = m p”,
 rpt gen_tac >> strip_tac >>
 `a <> p` by (first_x_assum (mp_tac o Q.SPEC `0`) >> simp [] >> metis_tac []) >>
 qpat_assum `!i. i < 8 ==> p <> a + n2w i` (fn outside =>
 let
     val nums = map (fn s => Parse.Term [QUOTE s])
       ["0:num","1:num","2:num","3:num","4:num","5:num","6:num","7:num"]
     fun bound n = prove (numSyntax.mk_less (n,numSyntax.term_of_int 8), DECIDE_TAC)
     val n2ws = [EVAL “n2w 0:word64”,EVAL “n2w 1:word64”,EVAL “n2w 2:word64”,
                 EVAL “n2w 3:word64”,EVAL “n2w 4:word64”,EVAL “n2w 5:word64”,
                 EVAL “n2w 6:word64”,EVAL “n2w 7:word64”]
     val rawfacts = map (fn i => MP (SPEC i outside) (bound i)) nums
     val facts = map (fn th => SIMP_RULE (srw_ss())
       ([allocatorGuard_add_zero021,allocatorGuard_n2w_zero021] @ n2ws) th) rawfacts
     val allfacts = facts @ map (fn th => MATCH_MP allocatorGuard_neq_sym021 th) facts
 in map_every assume_tac allfacts >>
    ASM_SIMP_TAC (srw_ss())
      ([storeLE021_def,combinTheory.UPDATE_def,allocatorGuard_add_zero021,
        allocatorGuard_n2w_zero021] @ n2ws)
 end));

val allocatorGuard_storeLE_congruence021 = prove(
 “!put m n (a:word64) (v:word64) (p:word64).
    m p = n p ==> storeLE021 put m a v p = storeLE021 put n a v p”,
 rpt gen_tac >> strip_tac >>
 ASM_SIMP_TAC (srw_ss())
   [storeLE021_def,combinTheory.UPDATE_def,EVAL “n2w 1:word64”,
    EVAL “n2w 2:word64”,EVAL “n2w 3:word64”,EVAL “n2w 4:word64”,
    EVAL “n2w 5:word64”,EVAL “n2w 6:word64”,EVAL “n2w 7:word64”]);

val allocatorGuard_storeLE_commute_left_hit021 = prove(
 “!put m (a:word64) (x:word64) (b:word64) (y:word64) (p:word64) i.
    i < 8 /\ p = a + n2w i /\
    (!i j. i < 8 /\ j < 8 ==> a + n2w i <> b + n2w j) ==>
    storeLE021 put (storeLE021 put m a x) b y p =
    storeLE021 put (storeLE021 put m b y) a x p”,
 rpt gen_tac >> strip_tac >>
 `!j. j < 8 ==> p <> b + n2w j` by metis_tac [] >>
 metis_tac [allocatorGuard_storeLE_outside021,allocatorGuard_storeLE_congruence021]);

val allocatorGuard_storeLE_commute_right_hit021 = prove(
 “!put m (a:word64) (x:word64) (b:word64) (y:word64) (p:word64) j.
    j < 8 /\ p = b + n2w j /\
    (!i j. i < 8 /\ j < 8 ==> a + n2w i <> b + n2w j) ==>
    storeLE021 put (storeLE021 put m a x) b y p =
    storeLE021 put (storeLE021 put m b y) a x p”,
 rpt gen_tac >> strip_tac >>
 `!i. i < 8 ==> p <> a + n2w i` by metis_tac [] >>
 metis_tac [allocatorGuard_storeLE_outside021,allocatorGuard_storeLE_congruence021]);

val allocatorGuard_storeLE_commute021 = prove(
 “!put m (a:word64) (x:word64) (b:word64) (y:word64) (p:word64).
    (!i j. i < 8 /\ j < 8 ==> a + n2w i <> b + n2w j) ==>
    storeLE021 put (storeLE021 put m a x) b y p =
    storeLE021 put (storeLE021 put m b y) a x p”,
 rpt gen_tac >> strip_tac >>
 Cases_on `?i. i < 8 /\ p = a + n2w i` >-
   (metis_tac [allocatorGuard_storeLE_commute_left_hit021]) >>
 Cases_on `?j. j < 8 /\ p = b + n2w j` >-
   (metis_tac [allocatorGuard_storeLE_commute_right_hit021]) >>
 `!i. i < 8 ==> p <> a + n2w i` by metis_tac [] >>
 `!j. j < 8 ==> p <> b + n2w j` by metis_tac [] >>
 metis_tac [allocatorGuard_storeLE_outside021]);

val allocatorGuard_storeLE_commute_function021 = prove(
 “!put m (a:word64) (x:word64) (b:word64) (y:word64).
    (!i j. i < 8 /\ j < 8 ==> a + n2w i <> b + n2w j) ==>
    storeLE021 put (storeLE021 put m a x) b y =
    storeLE021 put (storeLE021 put m b y) a x”,
 rpt gen_tac >> strip_tac >> rw [FUN_EQ_THM] >>
 metis_tac [allocatorGuard_storeLE_commute021]);

(* Cancel the common stack pointer before reasoning about natural offsets.
   The bound is 2^64. The stack pointer itself may wrap on subtraction. *)
val allocatorGuard_lane_cancel021 = prove(
 “!p a b i j:word64. (p - a) + i = (p - b) + j ==> i + b = j + a”,
 rpt gen_tac >> PURE_REWRITE_TAC [GSYM WORD_ADD_SUB_SYM] >>
 DISCH_THEN (mp_tac o AP_TERM “\x:word64. x + a + b”) >>
 BETA_TAC >> PURE_REWRITE_TAC [WORD_SUB_ADD,GSYM WORD_ADD_SUB_SYM] >>
 PURE_REWRITE_TAC [WORD_SUB_ADD,GSYM WORD_ADD_ASSOC,WORD_EQ_ADD_LCANCEL] >> simp []);

val allocatorGuard_lane_disjoint021 = prove(
 “!p:word64 a b i j. a + 8 <= b /\ b + 8 <= 18446744073709551616 /\ i < 8 /\ j < 8 ==>
   (p - n2w a) + n2w i <> (p - n2w b) + n2w j”,
 rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
 `i + b < 18446744073709551616 /\ j + a < 18446744073709551616` by
   (POP_ASSUM_LIST (map_every mp_tac) >> DECIDE_TAC) >>
 DISCH_THEN (mp_tac o AP_TERM “w2n:word64->num” o MATCH_MP allocatorGuard_lane_cancel021) >>
 PURE_REWRITE_TAC [word_add_n2w,w2n_n2w,EVAL “dimword (:64)”] >>
 ASM_SIMP_TAC bool_ss [LESS_MOD] >> POP_ASSUM_LIST (map_every mp_tac) >> DECIDE_TAC);

(* Changing memory away from every listed instruction byte preserves fetch
   evidence for both the guard and malloc code predicates. *)
val allocator_code_congruence021 = prove(
 “!bytes:(word64 # word8) list. !m n ex.
    EVERY (λ(p,b). m p = SOME b /\ ex p) bytes /\
    (!p b. MEM (p,b) bytes ==> n p = m p) ==>
    EVERY (λ(p,b). n p = SOME b /\ ex p) bytes”,
 Induct >> simp [] >> Cases >> simp [] >> metis_tac []);

fun requireClosedStore021 th =
 if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
 then () else raise Fail "unexpected dependency in allocator store helper";
val _ = List.app requireClosedStore021
 [allocatorGuard_storeLE_outside021, allocatorGuard_storeLE_commute_function021];
