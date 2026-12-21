val exec_separate = prove(
 “!ex:word64 -> bool a b. ~ex a /\ ex b ==> a <> b”,metis_tac []);
fun from_full_moves t pc =
 let val post = snd (dest_imp (concl (SPEC_ALL t)))
     val pre = “allocatorSizeFullCode021 m ex /\
       (!i. i < 4 ==> ~ex (a + n2w i)) /\ regs 10 = a /\ a && 3w = 0w /\
       bareStateL3021 m regs ^pc st”
 in GEN_ALL (prove(mk_imp(pre,post),
    strip_tac >> drule errno_sequence_bytes >> strip_tac >>
    qpat_assum `bareStateL3021 _ _ _ _`
      (strip_assume_tac o PURE_REWRITE_RULE [bareStateL3021_def]) >>
    qpat_x_assum `!p b. m p = SOME b ==> _` (fn th => imp_res_tac th) >>
    MATCH_MP_TAC (SPEC_ALL t) >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    gen_tac >> disch_tac >> conj_tac >>
    irule exec_separate >> qexists_tac `ex` >> simp []))
 end;
val malloc_full_store = from_full_moves malloc_errno_store_sequence “0x4d670w:word64”;
val realloc_full_store = from_full_moves realloc_errno_store_sequence “0x4e21ew:word64”;

val errno_slot_conditions = prove(
 “!m ex r. allocatorSizeFailurePre021 m ex r ==>
    (r 4 - 164w) && 3w = 0w /\ (!i. i < 4 ==> ~ex (r 4 - 164w + n2w i))”,
 simp [allocatorSizeFailurePre021_def,allocatorSizeErrnoSlotSafe021_def] >>
 metis_tac []);
local
 fun unpack th = CONJUNCTS (BETA_RULE (PURE_REWRITE_RULE [LET_THM] th))
 fun isBare t = same_const (fst (strip_comb t)) “bareStateL3021”
 fun bareFrom facts = valOf (List.find (isBare o concl) facts)
 fun atBare th state =
   let val t = SPEC_ALL th
       val p = valOf (List.find isBare (strip_conj (fst (dest_imp (concl t)))))
   in INST (fst (match_term p (concl state))) t end
 fun hostMem th = CONJUNCT1 (CONJUNCT2 (PURE_REWRITE_RULE [hostFrameL3021_def] th))
 fun runSuffix pre call store jump finish =
   let val facts = CONJUNCTS (ASSUME pre)
       val failure = hd facts and code = List.nth(facts,1)
       val (align,separate) = CONJ_PAIR (MATCH_MP errno_slot_conditions failure)
       val called = unpack (MATCH_MP call (CONJ code (bareFrom facts)))
       val storeTh = INST [“a:word64” |-> “(r:num -> word64) 4 - 164w”]
                          (atBare store (bareFrom called))
       val addressEq = List.nth (strip_conj (fst (dest_imp (concl storeTh))),2)
       val addr = TAC_PROOF ((map concl facts,addressEq),simp [combinTheory.UPDATE_APPLY])
       val written = unpack (MP storeTh (LIST_CONJ [code,separate,addr,align,bareFrom called]))
       val updated = MATCH_MP full_code_errno (CONJ code separate)
       val (ready,extra,mems) = case jump of
          NONE => (bareFrom written,[],[])
        | SOME j => let val (b,f) = CONJ_PAIR (MATCH_MP j (CONJ updated (bareFrom written)))
                        val pc = CONJUNCT1 (PURE_REWRITE_RULE [bareStateL3021_def] b)
                    in (b,[pc],[hostMem f]) end
       val inst = atBare finish ready
       val (conditions,_) = dest_imp (concl inst)
       val rules = facts @ [updated,ready] @ mems @ written @ [hostMem (List.last called)]
       val req = TAC_PROOF ((map concl rules,conditions),
                    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                    simp [combinTheory.UPDATE_APPLY])
       val resolved = foldl (fn (h,t) => PROVE_HYP h t) req rules
       val returned = unpack (MP inst resolved)
       fun pcs xs = List.filter (fn th => is_eq (concl th) andalso
         same_const (fst (strip_comb (lhs (concl th)))) “PC”) xs
       val postMem = PURE_REWRITE_RULE
           (mems @ written @ [hostMem (List.last called),List.last facts])
           (hostMem (List.last returned))
       val trace = pcs called @ pcs written @ extra @ pcs returned
       val _ = if length trace = (case jump of NONE => 17 | SOME _ => 21)
               then () else raise Fail "missing return-path PC"
       val data = LIST_CONJ (pcs called @ pcs written @ extra @ returned @ [postMem])
       val closed = foldl (fn (h,t) => PROVE_HYP h t) data facts
       val result = GEN_ALL (DISCH pre closed)
   in if null (hyp result) andalso (Tag.isEmpty (Thm.tag result) orelse Tag.isDisk (Thm.tag result)) then result else raise Fail "suffix assumptions" end
in
val malloc_suffix = runSuffix
 “allocatorSizeFailurePre021 m ex r /\ allocatorSizeFullCode021 mem ex /\
    bareStateL3021 mem base 0x4d668w start /\
    base 2 = r 2 - 64w /\ base 4 = r 4 /\
    base 22 = r 22 /\
    base 23 = r 23 /\
    base 24 = r 24 /\
    base 25 = r 25 /\
    base 26 = r 26 /\
    base 27 = r 27 /\
    start.MEM8 = allocatorMallocSavedTotalMem021 initial r”
 malloc_call_path malloc_full_store NONE malloc_restored_registers;

val realloc_suffix = runSuffix
 “allocatorSizeFailurePre021 m ex r /\ allocatorSizeFullCode021 mem ex /\
    bareStateL3021 mem base 0x4e216w start /\
    base 2 = r 2 - 80w /\ base 4 = r 4 /\
    base 24 = r 24 /\
    base 25 = r 25 /\
    base 26 = r 26 /\
    base 27 = r 27 /\
    start.MEM8 = allocatorGuardSavedTotalMem021 initial r”
 realloc_call_path realloc_full_store (SOME realloc_full_jump) realloc_restored_registers;

end;
