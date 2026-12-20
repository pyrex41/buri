fun publishArgs name =
 let val tm = #2 (valOf (List.find (fn (id,_) => id = name) goals))
     val site = hd (strip_conj (#1 (dest_imp (#2 (strip_forall tm)))))
 in #2 (strip_comb site) end;

fun pubFetch name sub ins =
 let val args = publishArgs name
     val off = List.nth(args,1)
     val bytes = subst [hd args |-> sub] (List.nth(args,2))
     val (raw,len,decoded) =
       if type_of ins = “:word16” then (“Half ^ins”,“2w:word64”,EVAL “DecodeRVC ^ins”)
       else (“riscv$Word ^ins”,“4w:word64”,EVAL “Decode ^ins”)
     val fetch = prove(
      “!m ex regs st.
       publishSite021 ^sub ^off ^bytes m ex regs st ==>
       ?s. Fetch () (clear_logs () st) = (F_Result ^raw,s) /\
           bareStateL3021 m regs (entry_pc021 ^sub + ^off) s /\
           hostFrameL3021 st s /\ Skip s = ^len”,
      rpt gen_tac >> rewrite_tac [publishSite021_def] >> strip_tac >>
      qexists_tac `SND (Fetch () (clear_logs () st))` >>
      imp_res_tac fetch_frame >>
      qpat_x_assum `bareStateL3021 _ _ _ _` (strip_assume_tac o
        SIMP_RULE (srw_ss()) [bareStateL3021_def,entry_pc021_def]) >>
      fs [entry_pc021_def] >>
      qpat_x_assum `!a b. _` (fn th => imp_res_tac th) >>
      simp [Fetch_def,translateAddr_def,vmType_def,LET_THM,rawReadInst_def,
            boolify8_n2w,clean_fields,delta_frame])
 in (fetch,decoded) end;
