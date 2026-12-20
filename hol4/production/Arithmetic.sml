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
