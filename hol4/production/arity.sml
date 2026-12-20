val aritySmall = prove(
  “!a. a < 256 ==> ((n2w a:word64) >>> 32 = 0w) /\ w2n (n2w a:word64) = a”,
  gen_tac >> strip_tac >>
  `a < 18446744073709551616` by decide_tac >>
  `a DIV 2 ** 32 = 0` by (simp [DIV_EQ_0] >> decide_tac) >>
  qspecl_then [`a`,`32`] mp_tac (INST_TYPE [alpha |-> ``:64``] n2w_DIV) >>
  simp [dimword_64,w2n_n2w]);
val arityLow = prove(“!x:word64. ((x << 8 || 63w) && 255w) = 63w”,blastLib.BBLAST_TAC);
val arityShift = prove(“!x y:word64. x >>> 32 = 0w /\ y >>> 32 = 0w ==>
    (x || y << 32) >>> 32 = y”,blastLib.BBLAST_TAC);
val arityGuard = prove(
  “!v h x y z:word64. (v && 7w = 5w) /\ (h && 255w = 55w) /\
    x >>> 32 = 0w /\ y >>> 32 = 0w /\ z >>> 32 = 0w ==>
    (fallthrough021 v h (x || (y << 32)) z <=> (x = z /\ y = 0w) \/ y = z)”,
  rpt gen_tac >> strip_tac >>
  `h <> ((z << 8) || 63w)` by (strip_tac >> gvs [arityLow]) >>
  simp [fallthrough021_def,arityShift] >>
  Cases_on `y = 0w` >> simp [] >>
  `x || y << 32 <> z` by metis_tac [arityShift] >> simp []);
val arityGeneral = prove(
  “!v h a b n. (v && 7w = 5w) /\ (h && 255w = 55w) /\
     a < 256 /\ b < 256 /\ n < 256 ==>
     (fallthrough021 v h (packed021 a b) (n2w n) <=> (a = n /\ b = 0) \/ b = n)”,
  rpt gen_tac >> strip_tac >>
  `a < 18446744073709551616 /\ b < 18446744073709551616 /\ n < 18446744073709551616` by decide_tac >>
  qspecl_then [`v`,`h`,`n2w a`,`n2w b`,`n2w n`] mp_tac arityGuard >>
  simp [aritySmall, packed021_def, n2w_11, dimword_64]);
val _ = solve "ordinary" (rpt strip_tac >> simp [arityGeneral] >> decide_tac);
val _ = solve "alternate" (rpt strip_tac >> `a < 256` by decide_tac >> simp [arityGeneral] >> decide_tac);
val _ = solve "zero_count" (rpt strip_tac >> simp [arityGeneral]);
val _ = solve "ordinary_witness" (map_every qexists_tac [`4101w`,`55w`,`1`,`1`] >> EVAL_TAC);
