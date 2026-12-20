val size_arith = rpt (pop_assum mp_tac) >> simp[] >> decide_tac;

(* Extract the quotient and remainder without expanding 64-bit arithmetic. *)
val sizes_unpack = prove(
 ``!k n shared. k < 16 /\ n < 2 ** 56 ==>
   sizes021_kind (sizes021_header k n shared) = k /\
   sizes021_size (sizes021_header k n shared) = n``,
 rpt gen_tac >> strip_tac >>
 PURE_REWRITE_TAC [sizes021_kind_def,sizes021_size_def,sizes021_header_def,w2n_n2w,dimword_64] >>
 qabbrev_tac `s = if shared then (128:num) else 0` >>
 `s = 0 \/ s = 128` by (unabbrev_all_tac >> Cases_on `shared` >> simp[]) >>
 `256*n+s+8*k+7 < 18446744073709551616` by size_arith >>
 pop_assum (fn th => PURE_REWRITE_TAC [MATCH_MP LESS_MOD th]) >>
 `(256*n+s+8*k+7) DIV 8 = 32*n+s DIV 8+k` by
   (irule DIV_UNIQUE >> qexists_tac `7` >> fs[] >> decide_tac) >>
 pop_assum (fn th => PURE_REWRITE_TAC [th]) >> (conj_tac
 >- (irule MOD_UNIQUE >> qexists_tac `2*n+s DIV 128` >> fs[] >> decide_tac)
 >> irule DIV_UNIQUE >> qexists_tac `s+8*k+7` >> size_arith));

(* Division with remainder handles empty and partial words uniformly. *)
val sizes_bytes = prove(
 ``!n m. sizes021_byte_words n <= m <=> 2 <= m /\ n <= 8 * (m - 1)``,
 simp[sizes021_byte_words_def,sizes021_floor_def] >>
 rpt gen_tac >> mp_tac (Q.SPEC `n+7` (MATCH_MP DIVISION (DECIDE ``0 < (8:num)``))) >>
 qspec_tac (`(n+7) MOD 8`,`r`) >> qspec_tac (`(n+7) DIV 8`,`q`) >>
 decide_tac);

val _ = solve "sizes_payload_minimal" (
 rpt gen_tac >> strip_tac >>
 mp_tac (Q.SPECL [`k`,`n`,`shared`] sizes_unpack) >>
 (impl_tac >- decide_tac >> strip_tac) >>
 fs[sizes021_obj_words_def,sizes_bytes,sizes021_floor_def] >> decide_tac);

val _ = solve "sizes_extent_supported" (
 gen_tac >>
 `sizes021_size h < 2 ** 56` by
   (simp[sizes021_size_def,DIV_LT_X] >> mp_tac (Q.ISPEC `h:word64` w2n_lt) >> simp[dimword_64]) >>
 `sizes021_kind h < 16` by (simp[sizes021_kind_def,MOD_LESS]) >>
 `(sizes021_size h + 7) DIV 8 < 2 ** 56` by
    (fs[DIV_LT_X] >> decide_tac) >>
 `sizes021_kind h = 0 \/ sizes021_kind h = 1 \/ sizes021_kind h = 2 \/ sizes021_kind h = 3 \/
  sizes021_kind h = 4 \/ sizes021_kind h = 5 \/ sizes021_kind h = 6 \/ sizes021_kind h = 7 \/
  sizes021_kind h = 8 \/ sizes021_kind h = 9 \/ sizes021_kind h = 10 \/ sizes021_kind h = 11 \/
  sizes021_kind h = 12 \/ sizes021_kind h = 13 \/ sizes021_kind h = 14 \/ sizes021_kind h = 15` by decide_tac >>
 fs[sizes021_obj_words_def,sizes021_byte_words_def,sizes021_floor_def] >>
 decide_tac);
