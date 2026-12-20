(* Shared signed range and overflow lemmas for both execution models. *)
open integer_wordTheory integerTheory buriRVEntryStepTheory;
val arSigned = prove(
 “!x:word64. signed021 x = w2i x”,
 ‘!x:word64. word_bit 63 x = word_msb x’ by simp[word_bit_def,word_msb_def] >>
 Cases >> simp[signed021_def,w2i_eq_w2n,word_msb_n2w_numeric,GSYM NOT_LESS] >> Cases_on ‘n < 9223372036854775808’ >> simp[]);
val arFit = prove(
 “!z:int. (-9223372036854775808 <= z /\ z < 9223372036854775808) <=>
   (w2i (i2w z:word64) = z)”,
 gen_tac >> eq_tac >> strip_tac
 >- (irule w2i_i2w >> simp[] >> intLib.ARITH_TAC)
 >> mp_tac (Q.ISPEC ‘i2w z:word64’ w2i_le) >> mp_tac (Q.ISPEC ‘i2w z:word64’ w2i_ge) >>
 simp[] >> intLib.ARITH_TAC);
val arBit = prove(
 “!x y z:word64. !c:bool.
   (((z ?? (x ?? y)) >>> 63) ?? (if c then 1w else 0w) = 0w) <=>
   ((word_msb z <> (word_msb x <> word_msb y)) = c)”,
 blastLib.BBLAST_TAC);
val arSum = prove(
 “!x y:word64. w2n (x+y) =
   if w2n x + w2n y < 18446744073709551616 then w2n x + w2n y
   else w2n x + w2n y - 18446744073709551616”,
 rpt gen_tac >> mp_tac (Q.SPEC ‘x:word64’ (INST_TYPE [alpha |-> “:64”] w2n_lt)) >>
 mp_tac (Q.ISPEC ‘y:word64’ w2n_lt) >>
 simp[word_add_def,w2n_n2w] >> rw[] >>
 irule MOD_UNIQUE >> qexists_tac ‘1’ >> decide_tac);
val arMSB = prove(
 “!x:word64. word_msb x <=> 9223372036854775808 <= w2n x”,
 Cases >> simp[word_msb_n2w_numeric]);
val arCarryAdd = prove(
 “!x y:word64. ((((x+y) ?? (x ?? y)) >>> 63) ?? (if x+y <+ y then 1w else 0w) = 0w) <=>
  (w2i (x+y) = w2i x + w2i y)”,
 rpt gen_tac >> mp_tac (Q.ISPECL [‘x:word64’,‘y:word64’] arSum) >>
 mp_tac (Q.ISPEC ‘x:word64’ w2n_lt) >> mp_tac (Q.ISPEC ‘y:word64’ w2n_lt) >>
 PURE_REWRITE_TAC [arBit,WORD_LO,(REWRITE_RULE [NOT_CLAUSES] (AP_TERM boolSyntax.negation (SPEC_ALL overflow)))] >> simp[arMSB] >> decide_tac);
val arCarrySub = prove(
 “!x y:word64. ((((x-y) ?? (x ?? y)) >>> 63) ?? (if x <+ y then 1w else 0w) = 0w) <=>
  (w2i (x-y) = w2i x - w2i y)”,
 rpt gen_tac >> mp_tac (Q.SPECL [‘x-y:word64’,‘y:word64’] arCarryAdd) >>
 PURE_REWRITE_TAC [WORD_SUB_ADD,INT_EQ_SUB_LADD,arBit] >> ONCE_REWRITE_TAC [EQ_SYM_EQ] >> METIS_TAC[]);
val arTags = prove(
 “!x y:word64. ((x || y) && 3w = 0w <=> x && 3w = 0w /\ y && 3w = 0w) /\
    (x && 3w = 0w /\ y && 3w = 0w ==> (x+y) && 3w = 0w /\ (x-y) && 3w = 0w)”,
 blastLib.BBLAST_TAC);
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
val fnAlign = prove(``!x:word64. 7w && (x+24w) = 7w && x``, blastLib.BBLAST_TAC);
val fnTags = prove(``!x y:word64. (3w && (x || y) = 0w) <=> (3w && x = 0w /\ 3w && y = 0w)``, WORD_DECIDE_TAC);
open integer_wordTheory integerTheory buriRVEntryStepTheory;
val fnTagOut = prove(``!x y:word64. 3w && x = 0w /\ 3w && y = 0w ==>
    3w && (x+y) = 0w /\ 3w && (x-y) = 0w``,blastLib.BBLAST_TAC);
val fnAddOk = prove(
 ``!x y:word64.
  (fit021 (value021 F x y) <=> signed021 (x+y) = value021 F x y) /\
  (((((x+y) ?? (x ?? y)) >>> 63) ?? (if x+y <+ y then 1w else 0w) = 0w) <=>
      fit021 (value021 F x y))``,
 rewrite_tac[fit021_def,value021_def,arSigned,arFit,arCarryAdd,word_add_i2w]);
val fnSubOk = prove(
 ``!x y:word64.
  (fit021 (value021 T x y) <=> signed021 (x-y) = value021 T x y) /\
  (((((x-y) ?? (x ?? y)) >>> 63) ?? (if x <+ y then 1w else 0w) = 0w) <=>
      fit021 (value021 T x y))``,
 rewrite_tac[fit021_def,value021_def,arSigned,arFit,arCarrySub,word_sub_i2w]);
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
