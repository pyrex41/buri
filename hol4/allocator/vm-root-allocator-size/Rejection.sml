local
 val forward_regs = prove(
  “!(r:num -> word64). ((6 =+ 0x4d22aw) ((10 =+ r 11) ((6 =+ 0x4e1eew) r))) =
       ((10 =+ r 11) ((6 =+ 0x4d22aw) r))”,
  gen_tac >> simp [FUN_EQ_THM,combinTheory.UPDATE_def] >> gen_tac >>
  rpt IF_CASES_TAC >> fs [])
 fun applyFacts facts th =
   let val req = fst (dest_imp (concl th))
       val pf = TAC_PROOF ((map concl facts,req),
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         fs [combinTheory.UPDATE_APPLY] >> TRY decide_tac)
   in MP th (foldl (fn (h,t) => PROVE_HYP h t) pf facts) end
 fun pcOf b = CONJUNCT1 (PURE_REWRITE_RULE [bareStateL3021_def] b)
 fun reject isNull id =
   let val ([m,ex,r,entry],body) = strip_forall (allocator_size_goal_named id)
       val (pre,post) = dest_imp body
       val facts = CONJUNCTS (ASSUME pre)
       val full = hd facts and failure = List.nth(facts,1)
       val compared = MATCH_MP compared_from_full full
       val cond = CONJUNCTS (PURE_REWRITE_RULE [allocatorSizeFailurePre021_def] failure)
       val codes = CONJUNCTS (PURE_REWRITE_RULE [allocatorSizeComparedCode021_def] compared)
       val rules = compared::facts @ cond @ codes
       val start = [m,ex,r,entry]
       val first = CONJUNCTS (applyFacts rules (SPECL start checked_allocator_realloc_entry_pcs))
       fun atState b th =
         let val [mem,regs,_,st] = snd (strip_comb (concl b))
         in applyFacts (b::rules) (SPECL [mem,ex,regs,st] th) end
       val delegate = if isNull then CONJUNCTS
           (SIMP_RULE (srw_ss()) [combinTheory.UPDATE_APPLY,forward_regs]
             (atState (List.last first) checked_allocator_null_delegation_pcs))
           else []
       val last = List.last (first @ delegate)
       val prefix = CONJUNCTS (atState last
           (if isNull then allocator_malloc_prefix_pcs else allocator_nonnull_prefix_pcs))
       val cmp = if isNull then checked_allocator_size_null_same_state_comparison
                 else checked_allocator_size_nonnull_same_state_comparison
       val negative = List.nth (rev facts,1)
       val branchFacts = CONJUNCTS (REWRITE_RULE [negative]
            (BETA_RULE (PURE_REWRITE_RULE [LET_THM] (applyFacts rules (SPECL start cmp)))))
       val b = hd branchFacts
       val [mem,base,_,branch] = snd (strip_comb (concl b))
       val regs = List.nth (snd (strip_comb (concl last)),1)
       val writable = PURE_REWRITE_RULE [allocatorSizeStackWritable021_def] (List.nth(cond,4))
       val sep = GEN “i:num” (DISCH “i < 80” (CONJUNCT2
          (MP (SPEC “i:num” writable) (ASSUME “i < 80”))))
       val saved = applyFacts [full,sep] (SPECL [m,ex,regs] full_code_saved)
       val memEq = EXT (valOf (List.find (is_forall o concl) branchFacts))
       val initial = if isNull then “FUNPOW Next 6 ^entry” else entry
       val suffix = SPECL [branch,r,mem,m,initial,ex,base]
          (if isNull then malloc_suffix else realloc_suffix)
       val more = CONJUNCTS saved @ [failure,b,REWRITE_RULE
           [malloc_saved_forward,guard_saved_forward] memEq]
       val req = fst (dest_imp (concl suffix))
       val pf = TAC_PROOF ((map concl more,req),rpt conj_tac >>
           TRY (first_assum ACCEPT_TAC) >>
           simp [allocatorGuardRegs021_def,allocatorMallocPrefixRegs021_def,
                 combinTheory.UPDATE_APPLY])
       val done = MP suffix (foldl (fn (h,t) => PROVE_HYP h t) pf more)
       val bound = if isNull then 35 else 38
       fun pow n =
         let val k = numSyntax.term_of_int n
             val target = funpow n (fn t => mk_comb (“Next”,t)) entry
         in prove(“FUNPOW Next ^k ^entry = ^target”,
           PURE_REWRITE_TAC (FUNPOW_SUC::CONJUNCT1 FUNPOW::
             List.tabulate(n,fn i => numLib.num_CONV (numSyntax.term_of_int(i+1)))) >> simp []) end
       val expand = map pow [6,if isNull then 18 else 17,bound]
       val ret = SIMP_RULE (srw_ss()) [] (SPEC “1w:word5”
           (List.last (CONJUNCTS (PURE_REWRITE_RULE [bareStateL3021_def] (List.last facts)))))
       val link = TRANS ret (hd cond)
       val result = CONJUNCTS (PURE_REWRITE_RULE expand done)
       val pcs = map (PURE_REWRITE_RULE expand)
           (map pcOf (first @ delegate) @ prefix @ [pcOf b]) @
           List.take (result,if isNull then 16 else 20)
       val p = “\i. PC (FUNPOW Next i ^entry) <> GPR 1w ^entry”
       val step = prove(“!n (P:num->bool). (!i. 0<i /\ i<n ==> P i) /\ P n ==>
                         !i. 0<i /\ i<SUC n ==> P i”,
           rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
           Cases_on `i=n` >> fs [] >> first_x_assum match_mp_tac >> decide_tac)
       fun extend (h,(i,prev)) =
          let val k = numSyntax.term_of_int i
              val neq = EQT_ELIM (SIMP_CONV (srw_ss()) [pow i,h,link] (mk_comb(p,k)))
              val next = MP (BETA_RULE (SPECL [k,p] step)) (CONJ prev (BETA_RULE neq))
          in (i+1,PURE_REWRITE_RULE [GSYM (numLib.num_CONV (numSyntax.term_of_int(i+1)))] next) end
       val baseCase = prove(“!i. 0<i /\ i<1 ==> ^p i”,simp [])
       val (_,early) = foldl extend (1,BETA_RULE baseCase) pcs
       val evidence = early::ret::pcOf b::branchFacts @ result
       val out = TAC_PROOF ((map concl evidence,post),
         PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> rpt conj_tac >>
         TRY (first_assum ACCEPT_TAC) >>
         simp (expand @ [malloc_saved_forward,guard_saved_forward]))
   in GENL start (DISCH pre (foldl (fn (h,t) => PROVE_HYP h t) out evidence)) end
in
fun discharge isNull name = solve name (ACCEPT_TAC (reject isNull name))
val existingRejected = discharge false "allocator_size_nonnull_oversize_returns_null"
val nullRejected = discharge true "allocator_size_null_oversize_returns_null"
val existingBound = solve "allocator_size_existing_backing_success_bound"
 (ACCEPT_TAC (MP existing_size_bound_if_rejected existingRejected))
val nullBound = solve "allocator_size_null_backing_success_bound"
 (ACCEPT_TAC (MP null_size_bound_if_rejected nullRejected))
val _ = solve "allocator_size_existing_growth_request_bound"
 (ACCEPT_TAC (allocator_size_existing_growth_from_raw existingBound))
val _ = solve "allocator_size_null_fallback_or_growth_bound"
 (ACCEPT_TAC (allocator_size_null_growth_from_raw nullBound))
end;
