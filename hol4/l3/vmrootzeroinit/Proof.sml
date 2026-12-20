val read_zero_prefix = prove(
 “!m (a:word64).
   (!i:num . i < 8 ==> m (a + n2w i) = SOME 0w) ==>
   readLE021 8 m a = SOME 0w”,
 rpt gen_tac >> strip_tac >>
 `m a = SOME 0w` by (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
 `m (a + 1w) = SOME 0w` by (first_x_assum (qspec_then `1` mp_tac) >> simp []) >>
 `m (a + 2w) = SOME 0w` by (first_x_assum (qspec_then `2` mp_tac) >> simp []) >>
 `m (a + 3w) = SOME 0w` by (first_x_assum (qspec_then `3` mp_tac) >> simp []) >>
 `m (a + 4w) = SOME 0w` by (first_x_assum (qspec_then `4` mp_tac) >> simp []) >>
 `m (a + 5w) = SOME 0w` by (first_x_assum (qspec_then `5` mp_tac) >> simp []) >>
 `m (a + 6w) = SOME 0w` by (first_x_assum (qspec_then `6` mp_tac) >> simp []) >>
 `m (a + 7w) = SOME 0w` by (first_x_assum (qspec_then `7` mp_tac) >> simp []) >>
 fs [EVAL “readLE021 8 m a”]);

val init_address_add = prove(
 “!(vm:word64) base i:num.
   (vm + n2w base) + n2w i = vm + n2w (base + i)”,
 rpt gen_tac >> metis_tac [GSYM WORD_ADD_ASSOC,word_add_n2w]);

val init_w2n_add = prove(
 “!(vm:word64) k:num. w2n vm + k < 2 ** 64 ==>
   w2n (vm + n2w k) = w2n vm + k”,
 rpt gen_tac >> strip_tac >>
 `vm = n2w (w2n vm)` by simp [] >>
 `vm + n2w k = n2w (w2n vm + k)` by metis_tac [word_add_n2w] >>
 `w2n (vm + n2w k) = (w2n vm + k) MOD dimword (:64)` by
   simp [w2n_n2w] >>
 `w2n vm + k < dimword (:64)` by fs [dimword_64] >>
 simp [LESS_MOD,dimword_64]);

val _ = solve "vm_root_init_zero_bytes_imply_three_fields"
 (rpt gen_tac >> strip_tac >>
  fs [vmRootInitZeroBytes021_def,vmRootInitNoWrap021_def] >>
  `(312w:word64) = n2w 312` by EVAL_TAC >>
  `(320w:word64) = n2w 320` by EVAL_TAC >>
  `(328w:word64) = n2w 328` by EVAL_TAC >>
  `!i:num . i < 8 ==> m ((vm + 312w) + n2w i) = SOME 0w` by
    (rpt strip_tac >>
     `((vm + 312w) + n2w i) = vm + n2w (312 + i)` by
       (PURE_REWRITE_TAC [Q.SPECL [`vm:word64`,`312`,`i:num`] init_address_add] >> REFL_TAC) >>
     `i < 24` by decide_tac >>
     qpat_x_assum `!j:num . j < 24 ==> _` (qspec_then `i` mp_tac) >>
     simp [] >> strip_tac >> metis_tac []) >>
  `!i:num . i < 8 ==> m ((vm + 320w) + n2w i) = SOME 0w` by
    (rpt strip_tac >>
     `312 + (8 + i) = 320 + i` by decide_tac >>
     `((vm + 320w) + n2w i) = vm + n2w (312 + (8 + i))` by
       (PURE_REWRITE_TAC [Q.SPECL [`vm:word64`,`320`,`i:num`] init_address_add] >>
        AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
     `8 + i < 24` by decide_tac >>
     qpat_x_assum `!j:num . j < 24 ==> _` (qspec_then `8 + i` mp_tac) >>
     simp [] >> strip_tac >> metis_tac []) >>
  `!i:num . i < 8 ==> m ((vm + 328w) + n2w i) = SOME 0w` by
    (rpt strip_tac >>
     `312 + (16 + i) = 328 + i` by decide_tac >>
     `((vm + 328w) + n2w i) = vm + n2w (312 + (16 + i))` by
       (PURE_REWRITE_TAC [Q.SPECL [`vm:word64`,`328`,`i:num`] init_address_add] >>
        AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
     `16 + i < 24` by decide_tac >>
     qpat_x_assum `!j:num . j < 24 ==> _` (qspec_then `16 + i` mp_tac) >>
     simp [] >> strip_tac >> metis_tac []) >>
  metis_tac [read_zero_prefix]);

val _ = solve "vm_root_init_zero_prefix_implies_three_fields"
 (rpt gen_tac >> strip_tac >>
  fs [vmRootInitZeroPrefix021_def,vmRootInitZeroBytes021_def,
      vmRootInitNoWrap021_def] >>
  `(312w:word64) = n2w 312` by EVAL_TAC >>
  `(320w:word64) = n2w 320` by EVAL_TAC >>
  `(328w:word64) = n2w 328` by EVAL_TAC >>
  `!i:num . i < 8 ==> m ((vm + 312w) + n2w i) = SOME 0w` by
    (rpt strip_tac >>
     `((vm + 312w) + n2w i) = vm + n2w (312 + i)` by
       (PURE_REWRITE_TAC [Q.SPECL [`vm:word64`,`312`,`i:num`] init_address_add] >> REFL_TAC) >>
     `312 + i < len` by decide_tac >>
     qpat_x_assum `!j:num . j < len ==> _` (qspec_then `312 + i` mp_tac) >>
     simp [] >> strip_tac >> metis_tac []) >>
  `!i:num . i < 8 ==> m ((vm + 320w) + n2w i) = SOME 0w` by
    (rpt strip_tac >>
     `312 + (8 + i) = 320 + i` by decide_tac >>
     `((vm + 320w) + n2w i) = vm + n2w (312 + (8 + i))` by
       (PURE_REWRITE_TAC [Q.SPECL [`vm:word64`,`320`,`i:num`] init_address_add] >>
        AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
     `320 + i < len` by decide_tac >>
     qpat_x_assum `!j:num . j < len ==> _` (qspec_then `320 + i` mp_tac) >>
     simp [] >> strip_tac >> metis_tac []) >>
  `!i:num . i < 8 ==> m ((vm + 328w) + n2w i) = SOME 0w` by
    (rpt strip_tac >>
     `312 + (16 + i) = 328 + i` by decide_tac >>
     `((vm + 328w) + n2w i) = vm + n2w (312 + (16 + i))` by
       (PURE_REWRITE_TAC [Q.SPECL [`vm:word64`,`328`,`i:num`] init_address_add] >>
        AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
     `328 + i < len` by decide_tac >>
     qpat_x_assum `!j:num . j < len ==> _` (qspec_then `328 + i` mp_tac) >>
     simp [] >> strip_tac >> metis_tac []) >>
  metis_tac [read_zero_prefix]);

val _ = solve "vm_root_init_zero_bytes_satisfiable"
 (qexists_tac `K (SOME (0w:word8))` >> qexists_tac `0w:word64` >>
  EVAL_TAC >> simp []);
val _ = solve "vm_root_init_nonwrap_satisfiable"
 (qexists_tac `0w:word64` >> EVAL_TAC);
val _ = solve "vm_root_init_offsets_nonwrapping"
 (rpt gen_tac >> strip_tac >> fs [vmRootInitNoWrap021_def] >>
  `2 ** 64 = 18446744073709551616` by EVAL_TAC >>
  `w2n vm + 312 < 2 ** 64 /\ w2n vm + 320 < 2 ** 64 /\
   w2n vm + 328 < 2 ** 64 /\ w2n vm + 335 < 2 ** 64` by
    (fs [] >> Omega.OMEGA_TAC) >>
  `(312w:word64) = n2w 312 /\ (320w:word64) = n2w 320 /\
   (328w:word64) = n2w 328 /\ (335w:word64) = n2w 335` by EVAL_TAC >>
  metis_tac [init_w2n_add]);
val _ = solve "vm_root_init_zero_prefix_satisfiable"
 (qexists_tac `K (SOME (0w:word8))` >> qexists_tac `0w:word64` >>
  qexists_tac `336` >>
  EVAL_TAC >> simp []);
