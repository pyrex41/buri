fun arExec eq =
 gen_tac >> Cases_on `regs 10 && 3w = 0w` >> Cases_on `regs 11 && 3w = 0w` >>
 Cases_on eq >>
 ASM_SIMP_TAC (list_ss ++ WORD_GROUND_ss)
 [contract021_def,arith021_def,run021_def,rv_step_def,rv_arithmetic_decodes,
  rv_entry_op_case_def,optionTheory.option_case_def,pairTheory.pair_case_def,
  arTags,arSigned,arFit,word_add_i2w,word_sub_i2w,arCarryAdd,arCarrySub,
  EVAL “dimword (:64)”,word_add_n2w,n2w_11,WORD_ADD_0,WORD_SUB_RZERO,word_bit_n2w,bitTheory.BIT_def,LET_THM] >> TRY (metis_tac[arTags]);
val _ = solve "arith_add" (arExec `w2i (regs 10 + regs 11) = w2i (regs 10) + w2i (regs 11)`);
val _ = solve "arith_sub" (arExec `w2i (regs 10 - regs 11) = w2i (regs 10) - w2i (regs 11)`);

(* Follow the captured function PCs under the frame premises. *)
open buriRVEntryStepTheory buriRVDispatchTheory;
val _ = numLib.prefer_num();
val fnBank = prove(
 ``!regs. from_bank021 (GENLIST regs 32) = (\i. if i < 32 then regs i else 0w)``,
 simp[FUN_EQ_THM,from_bank021_def] >> rw[] >> simp[listTheory.EL_GENLIST]);
val fnStep = prove(
 ``!n mem pc regs. follow021 (SUC n) mem pc regs =
     case fetch_trace pc of NONE => NONE
     | SOME ins => case rv_step mem ins pc (\i. if i < 32 then regs i else 0w) of
                     NONE => NONE | SOME (dest,post) => follow021 n mem dest post``,
 simp[follow021_def,follow_bank021_def,fnBank]);
val fnZero = prove(
 ``!mem pc regs. follow021 0 mem pc regs = SOME (pc,\i. if i < 32 then regs i else 0w)``,
 simp[follow021_def,follow_bank021_def,fnBank]);
fun fnAt pc =
 let val fetch = EVAL ``fetch_trace ^pc``
     val ins = rand (rhs (concl fetch))
 in [fetch,EVAL ``rv_step mem ^ins ^pc regs``] end;
fun fnCode sub =
 let val base = if sub then 0x13df60 else 0x13d830
     val offsets = [0,2,10,12,14,18,22,26,30,if sub then 34 else 32,36,40,44,48,52,54,56,60]
 in List.concat (map (fn i => fnAt (wordsSyntax.mk_word(Arbnum.fromInt(base+i),Arbnum.fromInt 64))) offsets) end;
val fnSteps = fnZero :: List.tabulate (18,fn n =>
  CONV_RULE (LAND_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV EVAL))))) (SPEC (numSyntax.term_of_int n) fnStep |> SPEC_ALL));
(* Prove fetch and step rewrites at possible PCs. The follow021 recursion
   still selects each next PC from the instruction result. *)
fun fnTac sub =
 let val code = fnCode sub
     val ok = Q.SPECL [`(regs:num -> word64) 18`,`y:word64`]
                       (if sub then fnSubOk else fnAddOk)
              |> SIMP_RULE (srw_ss()) []
     val steps = fnAlign::fnTags::(fnSteps @ code)
 in rpt gen_tac >>
    simp[frame021_def,function021_def,entry_pc021_def,LET_THM] >> strip_tac >>
    Cases_on `3w && regs 18 = 0w` >> Cases_on `3w && y = 0w` >>
    simp steps >>
    assume_tac ok >> imp_res_tac fnTagOut >>
    Cases_on (if sub then `fit021 (value021 T (regs 18) y)`
              else `fit021 (value021 F (regs 18) y)`) >>
    fs steps
 end;
val _ = solve "function_add" (fnTac false);
val _ = solve "function_sub" (fnTac true);
