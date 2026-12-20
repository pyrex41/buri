val alloc_room = prove(
 ``!hp limitp:word64. w2n hp <= w2n limitp ==>
     allocation021_room hp limitp = (w2n limitp - w2n hp) DIV 8``,
 rpt strip_tac >>
 `w2n limitp - w2n hp < dimword (:64)` by
   (mp_tac (ISPEC ``limitp:word64`` w2n_lt) >> simp[dimword_64] >> Omega.OMEGA_TAC) >>
 `(limitp:word64) - hp = n2w (w2n limitp - w2n hp)` by
    simp[WORD_EQ_SUB_RADD,word_add_def,w2n_n2w,LESS_MOD, SUB_ADD] >>
 simp[allocation021_room_def,w2n_n2w,LESS_MOD]);
val alloc_bump = prove(
 ``!hp:word64. !n. w2n hp + 8*n < dimword (:64) ==>
      w2n (allocation021_bump hp n) = w2n hp + 8*n``,
 rpt strip_tac >>
 `8*n < dimword (:64)` by Omega.OMEGA_TAC >>
 fs[allocation021_bump_def,word_add_def,w2n_n2w,LESS_MOD,dimword_64] >> Omega.OMEGA_TAC);
val alloc_advance = prove(
 ``!hp limitp n. allocation021_valid hp limitp /\ 8 * n <= w2n limitp - w2n hp ==>
   allocation021_valid (allocation021_bump hp n) limitp /\
   w2n (allocation021_bump hp n) = w2n hp + 8*n /\
   allocation021_room (allocation021_bump hp n) limitp + n = allocation021_room hp limitp /\
   (!i. i < n ==> w2n (allocation021_bump hp i) = w2n hp + 8*i /\
                   w2n (allocation021_bump hp i) + 8 <= w2n (allocation021_bump hp n))``,
 rewrite_tac [allocation021_valid_def] >>
 rpt gen_tac >> strip_tac >>
 `w2n limitp < dimword (:64)` by metis_tac[w2n_lt] >>
 `!j. j <= n ==> w2n (allocation021_bump hp j) = w2n hp + 8*j` by
   (rpt strip_tac >> irule alloc_bump >> Omega.OMEGA_TAC) >>
 `w2n (allocation021_bump hp n) <= w2n limitp` by (simp[] >> Omega.OMEGA_TAC) >>
 asm_simp_tac pure_ss [alloc_room] >>
 rpt strip_tac >> fs[] >> TRY (first_x_assum (qspec_then `i` mp_tac)) >> Omega.OMEGA_TAC);
val alloc_trigger = prove(
 ``!hp limitp n stress. allocation021_valid hp limitp ==>
   ((allocation021_room hp limitp < n \/ (stress <> 0 /\ allocation021_room hp limitp > stress)) <=>
    (w2n limitp - w2n hp < 8 * n \/ (0 < stress /\ 8 * stress < w2n limitp - w2n hp)))``,
 rw[allocation021_valid_def] >> simp[alloc_room] >> Omega.OMEGA_TAC);

val _ = solve "allocation_fast_interval"
 (rpt gen_tac >> strip_tac >>
  PairCases_on `slow` >>
  qexists_tac `allocation021_bump hp n` >>
  (conj_tac >- (simp[allocation021_run_def,LET_THM,alloc_trigger] >> Omega.OMEGA_TAC)) >>
  irule alloc_advance >> simp[]);

val _ = solve "allocation_slow_outcome"
 (rpt gen_tac >> strip_tac >>
  Cases_on `ok` >> fs[allocation021_run_def,LET_THM,alloc_trigger] >>
  IF_CASES_TAC >> fs[] >>
  mp_tac (Q.SPECL [`hp1`,`lim1`,`n`] alloc_advance) >> simp[]);
