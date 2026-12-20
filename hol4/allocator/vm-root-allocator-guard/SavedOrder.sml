(* Move the final save past the preceding eight writes under byte disjointness. *)
val allocatorGuard_saved_order_premise021 =
 “(!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x40w) + n2w i <> (r 2 - 0x48w) + n2w j) /\
  (!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x38w) + n2w i <> (r 2 - 0x48w) + n2w j) /\
  (!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x30w) + n2w i <> (r 2 - 0x48w) + n2w j) /\
  (!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x28w) + n2w i <> (r 2 - 0x48w) + n2w j) /\
  (!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x20w) + n2w i <> (r 2 - 0x48w) + n2w j) /\
  (!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x18w) + n2w i <> (r 2 - 0x48w) + n2w j) /\
  (!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x10w) + n2w i <> (r 2 - 0x48w) + n2w j) /\
  (!i j. i < 8 /\ j < 8 ==> ((r:num->word64) 2 - 0x08w) + n2w i <> (r 2 - 0x48w) + n2w j)”;

val allocatorGuard_saved_mem_order021 = prove(
 “!m (r:num->word64). ^allocatorGuard_saved_order_premise021 ==>
    storeLE021 SOME
     (storeLE021 SOME
      (storeLE021 SOME
       (storeLE021 SOME
        (storeLE021 SOME
         (storeLE021 SOME
          (storeLE021 SOME
           (storeLE021 SOME
            (storeLE021 SOME m (r 2 - 0x08w) (r 1))
            (r 2 - 0x10w) (r 8))
           (r 2 - 0x18w) (r 9))
          (r 2 - 0x20w) (r 18))
         (r 2 - 0x28w) (r 19))
        (r 2 - 0x30w) (r 20))
       (r 2 - 0x38w) (r 21))
      (r 2 - 0x40w) (r 22))
     (r 2 - 0x48w) (r 23) = allocatorGuardSavedMem021 m r”,
 rpt gen_tac >> strip_tac >>
 let val ds = CONJUNCTS (ASSUME allocatorGuard_saved_order_premise021)
     fun tm s = Parse.Term [QUOTE s]
     val put = tm "SOME:word8 -> word8 option"
     val mem = tm "m:word64 -> word8 option"
     val a23 = tm "(r:num->word64) 2 - 0x48w"
     val v23 = tm "(r:num->word64) 23"
     val offsets = ["0x40w","0x38w","0x30w","0x28w","0x20w","0x18w","0x10w","0x08w"]
     val regs = ["22","21","20","19","18","9","8","1"]
     fun swap (off,reg,disj) =
       let val args = [put,mem,tm ("(r:num->word64) 2 - " ^ off),
                       tm ("(r:num->word64) " ^ reg),a23,v23]
       in let val c0 = INST_TYPE [alpha |-> “:word8 option”] allocatorGuard_storeLE_commute_function021
              val c1 = SPEC put c0
              val c2 = SPEC mem c1
              val c3 = SPEC (List.nth(args,2)) c2
              val c4 = SPEC (List.nth(args,3)) c3
              val c5 = SPEC a23 c4
              val c6 = SPEC v23 c5
          in MP c6 disj end end
     val swaps = ListPair.mapEq (fn ((off,reg),disj) => swap (off,reg,disj))
       (ListPair.zip (offsets,regs),ds)
 in map_every assume_tac ds >>
    ASM_REWRITE_TAC [allocatorGuardSavedMem021_def] >>
    ASM_REWRITE_TAC swaps
 end);

val allocatorGuard_saved_total_mem_order021 = prove(
 “!s (r:num->word64). ^allocatorGuard_saved_order_premise021 ==>
    storeLE021 I
     (storeLE021 I
      (storeLE021 I
       (storeLE021 I
        (storeLE021 I
         (storeLE021 I
          (storeLE021 I
           (storeLE021 I
            (storeLE021 I s.MEM8 (r 2 - 0x08w) (r 1))
            (r 2 - 0x10w) (r 8))
           (r 2 - 0x18w) (r 9))
          (r 2 - 0x20w) (r 18))
         (r 2 - 0x28w) (r 19))
        (r 2 - 0x30w) (r 20))
       (r 2 - 0x38w) (r 21))
      (r 2 - 0x40w) (r 22))
     (r 2 - 0x48w) (r 23) = allocatorGuardSavedTotalMem021 s r”,
 rpt gen_tac >> strip_tac >>
 let val ds = CONJUNCTS (ASSUME allocatorGuard_saved_order_premise021)
     fun tm t = Parse.Term [QUOTE t]
     val put = tm "I:word8 -> word8"
     val mem = tm "m:word64 -> word8"
     val a23 = tm "(r:num->word64) 2 - 0x48w"
     val v23 = tm "(r:num->word64) 23"
     val offsets = ["0x40w","0x38w","0x30w","0x28w","0x20w","0x18w","0x10w","0x08w"]
     val regs = ["22","21","20","19","18","9","8","1"]
     fun swap (off,reg,disj) =
       let val args = [put,mem,tm ("(r:num->word64) 2 - " ^ off),
                       tm ("(r:num->word64) " ^ reg),a23,v23]
           val c0 = INST_TYPE [alpha |-> “:word8”] allocatorGuard_storeLE_commute_function021
           val c1 = SPEC put c0
           val c2 = SPEC mem c1
           val c3 = SPEC (List.nth(args,2)) c2
           val c4 = SPEC (List.nth(args,3)) c3
           val c5 = SPEC a23 c4
           val c6 = SPEC v23 c5
       in MP c6 disj end
     val swaps = ListPair.mapEq (fn ((off,reg),disj) => swap (off,reg,disj))
       (ListPair.zip (offsets,regs),ds)
 in map_every assume_tac ds >>
    ASM_REWRITE_TAC [allocatorGuardSavedTotalMem021_def] >>
    ASM_REWRITE_TAC swaps
 end);
fun mk_lane_disjoint (outer,inner) =
  let
    fun t s = Parse.Term [QUOTE s]
    val q = t ("!base:word64 i j. i < 8 /\\ j < 8 ==> " ^
      "(base - " ^ outer ^ ") + n2w i <> (base - " ^ inner ^ ") + n2w j")
  in prove (q,
       rpt gen_tac >> strip_tac >>
       `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7` by DECIDE_TAC >>
       `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7` by DECIDE_TAC >>
       fs [] >> blastLib.BBLAST_TAC)
  end;

val allocatorGuard_lane_disjoint_40_48 = mk_lane_disjoint ("0x40w","0x48w");
val allocatorGuard_lane_disjoint_38_48 = mk_lane_disjoint ("0x38w","0x48w");
val allocatorGuard_lane_disjoint_30_48 = mk_lane_disjoint ("0x30w","0x48w");
val allocatorGuard_lane_disjoint_28_48 = mk_lane_disjoint ("0x28w","0x48w");
val allocatorGuard_lane_disjoint_20_48 = mk_lane_disjoint ("0x20w","0x48w");
val allocatorGuard_lane_disjoint_18_48 = mk_lane_disjoint ("0x18w","0x48w");
val allocatorGuard_lane_disjoint_10_48 = mk_lane_disjoint ("0x10w","0x48w");
val allocatorGuard_lane_disjoint_08_48 = mk_lane_disjoint ("0x08w","0x48w");

val allocatorGuard_saved_order_disjoint021 = prove(
 “!r:num->word64. ^allocatorGuard_saved_order_premise021”,
 rpt gen_tac >> rpt conj_tac >>
 metis_tac [allocatorGuard_lane_disjoint_40_48,
           allocatorGuard_lane_disjoint_38_48,
           allocatorGuard_lane_disjoint_30_48,
           allocatorGuard_lane_disjoint_28_48,
           allocatorGuard_lane_disjoint_20_48,
           allocatorGuard_lane_disjoint_18_48,
           allocatorGuard_lane_disjoint_10_48,
           allocatorGuard_lane_disjoint_08_48]);

(* Discharge the lane premise for each memory representation. *)
fun saved_order_without_premise th =
 let val (args,_) = strip_forall (concl th)
     val regs = List.last args
     val separated = SPEC regs allocatorGuard_saved_order_disjoint021
 in GENL args (MP (SPECL args th) separated) end;

val allocatorGuard_saved_mem_order_unconditional021 =
  saved_order_without_premise allocatorGuard_saved_mem_order021;
val allocatorGuard_saved_total_mem_order_unconditional021 =
  saved_order_without_premise allocatorGuard_saved_total_mem_order021;
