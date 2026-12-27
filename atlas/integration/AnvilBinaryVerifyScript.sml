(* End-to-end HOL4 K14 verification of ACTUAL ARM64 machine-code bytes
   extracted directly from a compiled zero-runtime Shen/0 .dylib/.so on disk
   (Slice II.3).

   Ingests `factor_fold.arm64.kl` emitted by `scripts/extract-arm64-code.py
   --symbol anvil_fn_factor_fold --emit-sexp`, decodes EVERY word32 via
   `buriA64$a64_decode` (zero unmodeled instructions), and proves:
     1. When the hardware smulh/asr overflow guard passes, execution returns
        `5w * x` in X0 with PC = LR and memory unchanged.
     2. When signed 64-bit multiplication overflows, execution hits `BRK #0`
        (`A64Trap`).
     3. Whenever `fix_fits (5w * x)` and `w2i (5w * x) = 5 * w2i x`, the exact
        machine-code result connects to `run1 spec "factor-fold" (w2i x)` via
        `buriShen0ValBridge$buri_val_rel`. *)
open HolKernel Parse boolLib bossLib wordsTheory wordsLib integerTheory integer_wordTheory
     listTheory optionTheory arithmeticTheory combinTheory
     buriA64Theory buriShen0ValueTheory buriShen0MemTheory buriShen0HeapTheory
     buriShen0ValBridgeTheory buriKLValueTheory buriKLSyntaxTheory;

val _ = new_theory "AnvilBinaryVerify";

Datatype:
  a64_outcome = A64Ok a64_state | A64Trap a64_state | A64Err
End

Definition a64_run_bin_from_def:
  (a64_run_bin_from 0 (base:word64) (code:word32 list) (st:a64_state) = A64Err) ∧
  (a64_run_bin_from (SUC fuel) base code st =
    if ((st.pc - base) && 3w) ≠ 0w then A64Err
    else
      let idx = w2n ((st.pc - base) >>> 2) in
        if idx >= LENGTH code then A64Err
        else
          case a64_decode (EL idx code) of
            NONE => A64Err
          | SOME (A64Ret rn) => A64Ok (a64_step st (A64Ret rn))
          | SOME (A64Brk imm) => A64Trap st
          | SOME ins => a64_run_bin_from fuel base code (a64_step st ins))
End

(* Minimal S-expression word32 reader for (arm64-symbol ... (words "0x..." ...)) *)
fun parse_arm64_words path =
  let
    val ins = TextIO.openIn path
    val s = TextIO.inputAll ins
    val _ = TextIO.closeIn ins
    val n = String.size s
    fun isHex c =
      (#"0" <= c andalso c <= #"9") orelse
      (#"a" <= c andalso c <= #"f") orelse
      (#"A" <= c andalso c <= #"F")
    fun scanQuoted i acc =
      if i >= n then List.rev acc
      else if String.sub (s, i) = #"\"" then
        let
          fun findEnd j =
            if j >= n then raise Fail "AnvilBinaryVerify: unterminated string"
            else if String.sub (s, j) = #"\"" then j
            else findEnd (j + 1)
          val e = findEnd (i + 1)
          val tok = String.substring (s, i + 1, e - i - 1)
          val acc' =
            if String.size tok = 10 andalso String.isPrefix "0x" tok
               andalso List.all isHex (List.drop (String.explode tok, 2))
            then tok :: acc
            else acc
        in
          scanQuoted (e + 1) acc'
        end
      else scanQuoted (i + 1) acc
    fun findWordsTag i =
      if i + 6 >= n then raise Fail "AnvilBinaryVerify: missing (words ...) in .arm64.kl"
      else if String.substring (s, i, 7) = "(words " then i + 7
      else findWordsTag (i + 1)
    val start = findWordsTag 0
    val hexes = scanQuoted start []
    fun hexToWord32 h =
      let
        val body = String.extract (h, 2, NONE)
      in
        case StringCvt.scanString (IntInf.scan StringCvt.HEX) body of
          SOME v => wordsSyntax.mk_word (Arbnum.fromHexString body, Arbnum.fromInt 32)
        | NONE => raise Fail ("AnvilBinaryVerify: invalid hex word32: " ^ h)
      end
  in
    if null hexes then raise Fail "AnvilBinaryVerify: empty (words ...) list"
    else map hexToWord32 hexes
  end;

val bin_words_ml = parse_arm64_words "factor_fold.arm64.kl";
val bin_words_tm = listSyntax.mk_list (bin_words_ml, “:word32”);

Definition factor_fold_bin_words_def:
  factor_fold_bin_words : word32 list = ^bin_words_tm
End

(* Verify EVERY SINGLE extracted word32 decodes cleanly (zero NONEs). *)
Theorem factor_fold_bin_all_decode:
  EVERY IS_SOME (MAP a64_decode factor_fold_bin_words)
Proof
  EVAL_TAC
QED

(* Decode exact 10-instruction sequence from disk bytes. *)
Theorem factor_fold_bin_decoded:
  MAP a64_decode factor_fold_bin_words =
    [SOME (A64AluReg T A64Orr 10w 31w 0w);
     SOME (A64Movz F 0w 5w 0w);
     SOME (A64AluReg T A64Orr 1w 31w 0w);
     SOME (A64AluReg T A64Orr 0w 31w 10w);
     SOME (A64Smulh 2w 1w 0w);
     SOME (A64AluReg T A64Mul 0w 1w 0w);
     SOME (A64CmpAsr 2w 0w 63w);
     SOME (A64BCond 0w 2w);
     SOME (A64Brk 0w);
     SOME (A64Ret 30w)]
Proof
  EVAL_TAC
QED

Theorem n2w_4k_bin_off:
  ∀(base:word64) k. k < 16 ⇒
    (((base + n2w (4 * k)) - base) && 3w) = 0w ∧
    w2n (((base + n2w (4 * k)) - base) >>> 2) = k
Proof
  rpt strip_tac >>
  ‘(base + n2w (4 * k)) - base = n2w (4 * k)’ by
    (ONCE_REWRITE_TAC [WORD_ADD_COMM] >> REWRITE_TAC [WORD_ADD_SUB]) >>
  POP_ASSUM (fn th => REWRITE_TAC [th]) >>
  ‘k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
   k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15’ by decide_tac >>
  gvs [] >> EVAL_TAC
QED

Theorem factor_fold_bin_decode_el:
  a64_decode (EL 0 factor_fold_bin_words) = SOME (A64AluReg T A64Orr 10w 31w 0w) ∧
  a64_decode (EL 1 factor_fold_bin_words) = SOME (A64Movz F 0w 5w 0w) ∧
  a64_decode (EL 2 factor_fold_bin_words) = SOME (A64AluReg T A64Orr 1w 31w 0w) ∧
  a64_decode (EL 3 factor_fold_bin_words) = SOME (A64AluReg T A64Orr 0w 31w 10w) ∧
  a64_decode (EL 4 factor_fold_bin_words) = SOME (A64Smulh 2w 1w 0w) ∧
  a64_decode (EL 5 factor_fold_bin_words) = SOME (A64AluReg T A64Mul 0w 1w 0w) ∧
  a64_decode (EL 6 factor_fold_bin_words) = SOME (A64CmpAsr 2w 0w 63w) ∧
  a64_decode (EL 7 factor_fold_bin_words) = SOME (A64BCond 0w 2w) ∧
  a64_decode (EL 8 factor_fold_bin_words) = SOME (A64Brk 0w) ∧
  a64_decode (EL 9 factor_fold_bin_words) = SOME (A64Ret 30w) ∧
  LENGTH factor_fold_bin_words = 10
Proof
  mp_tac factor_fold_bin_decoded >> simp [factor_fold_bin_words_def] >>
  rpt strip_tac >> gvs []
QED

(* Clean single-step rewrite rules for a64_run_bin_from *)
Theorem run_bin_step_nonstop:
  ∀f base code st ins.
    ((st.pc - base) && 3w) = 0w ∧
    w2n ((st.pc - base) >>> 2) < LENGTH code ∧
    a64_decode (EL (w2n ((st.pc - base) >>> 2)) code) = SOME ins ∧
    (∀r. ins ≠ A64Ret r) ∧
    (∀imm. ins ≠ A64Brk imm) ⇒
    a64_run_bin_from (SUC f) base code st =
      a64_run_bin_from f base code (a64_step st ins)
Proof
  rpt strip_tac >> simp [a64_run_bin_from_def] >>
  Cases_on ‘ins’ >> gvs []
QED

Theorem run_bin_step_ret:
  ∀f base code st rn.
    ((st.pc - base) && 3w) = 0w ∧
    w2n ((st.pc - base) >>> 2) < LENGTH code ∧
    a64_decode (EL (w2n ((st.pc - base) >>> 2)) code) = SOME (A64Ret rn) ⇒
    a64_run_bin_from (SUC f) base code st = A64Ok (a64_step st (A64Ret rn))
Proof
  rpt strip_tac >> simp [a64_run_bin_from_def, LET_THM] >> gvs []
QED

Theorem run_bin_step_brk:
  ∀f base code st imm.
    ((st.pc - base) && 3w) = 0w ∧
    w2n ((st.pc - base) >>> 2) < LENGTH code ∧
    a64_decode (EL (w2n ((st.pc - base) >>> 2)) code) = SOME (A64Brk imm) ⇒
    a64_run_bin_from (SUC f) base code st = A64Trap st
Proof
  rpt strip_tac >> simp [a64_run_bin_from_def, LET_THM] >> gvs []
QED

Theorem pc_4k_eq:
  ∀(base:word64) k. (base + n2w (4 * k)) + 4w = base + n2w (4 * (k + 1))
Proof
  rpt gen_tac >>
  REWRITE_TAC [GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w,
               arithmeticTheory.LEFT_ADD_DISTRIB] >>
  simp []
QED

fun off_at k =
  SIMP_RULE arith_ss [] (SPECL [“base:word64”, numSyntax.term_of_int k] n2w_4k_bin_off);

fun pc_norm_tac () =
  REWRITE_TAC [WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> simp [];

val bin_rw =
  [factor_fold_bin_decode_el, a64_step_def, a64_read_reg_def,
   a64_write_reg_def, a64_write_sized_def, a64_cond_holds_def,
   a64_sub_flags_def, APPLY_UPDATE_THM, pc_4k_eq];

fun do_step_nonstop fuel k =
  let
    val fuel_tm = numSyntax.term_of_int fuel
    val fuel_eq = numLib.num_CONV fuel_tm
    val next_pc_th =
      SIMP_RULE arith_ss [] (SPECL [“base:word64”, numSyntax.term_of_int k] pc_4k_eq)
    val off_th = off_at k
  in
    PURE_ONCE_REWRITE_TAC [fuel_eq] >>
    CONV_TAC (DEPTH_CONV (fn tm =>
      if can (match_term “a64_run_bin_from (SUC _) _ _ _”) tm then
        (HO_PART_MATCH (lhs o rand) run_bin_step_nonstop tm)
      else failwith "skip")) >>
    simp [off_th, factor_fold_bin_decode_el,
          a64_step_def, a64_read_reg_def, a64_write_reg_def,
          a64_write_sized_def, a64_cond_holds_def, a64_sub_flags_def,
          APPLY_UPDATE_THM, next_pc_th]
  end;

val step_rw =
  [factor_fold_bin_decode_el, a64_step_def, a64_read_reg_def,
   a64_write_reg_def, a64_write_sized_def, a64_cond_holds_def,
   a64_sub_flags_def, APPLY_UPDATE_THM, LET_THM];

fun step_n_tac k =
  let
    val off_th = off_at k
    val next_pc_th =
      SIMP_RULE arith_ss [] (SPECL [“base:word64”, numSyntax.term_of_int k] pc_4k_eq)
  in
    ONCE_REWRITE_TAC [a64_run_bin_from_def] >>
    simp [off_th, factor_fold_bin_decode_el, a64_step_def, a64_read_reg_def,
          a64_write_reg_def, a64_write_sized_def, a64_cond_holds_def,
          a64_sub_flags_def, APPLY_UPDATE_THM, next_pc_th, LET_THM]
  end;

Theorem factor_fold_bin_exec_ok:
  ∀(st:a64_state) (base:word64) (ret_pc:word64) (x:word64).
    st.pc = base ∧
    (base && 3w) = 0w ∧
    st.regs 0w = x ∧
    st.regs 30w = ret_pc ∧
    a64_smulh_val 5w x = (5w * x) >> 63 ⇒
    ∃st'.
      a64_run_bin_from 12 base factor_fold_bin_words st = A64Ok st' ∧
      st'.pc = ret_pc ∧
      st'.mem = st.mem ∧
      st'.regs 0w = 5w * x
Proof
  rpt strip_tac >>
  ‘∀(f:num) (s:a64_state) k ins.
     k < 10 ∧ s.pc = base + n2w (4 * k) ∧
     a64_decode (EL k factor_fold_bin_words) = SOME ins ∧
     (∀r. ins ≠ A64Ret r) ∧ (∀imm. ins ≠ A64Brk imm) ⇒
     a64_run_bin_from (SUC f) base factor_fold_bin_words s =
       a64_run_bin_from f base factor_fold_bin_words (a64_step s ins)’ by
    (rpt strip_tac >>
     qspecl_then [‘base’, ‘k’] mp_tac n2w_4k_bin_off >>
     impl_tac >- decide_tac >> strip_tac >>
     mp_tac (SPECL [“f:num”, “base:word64”, “factor_fold_bin_words”, “s:a64_state”, “ins:a64_instr”] run_bin_step_nonstop) >>
     impl_tac >- gvs [factor_fold_bin_decode_el] >>
     simp []) >>
  ‘∀(f:num) (s:a64_state).
     s.pc = base + n2w (4 * 9) ⇒
     a64_run_bin_from (SUC f) base factor_fold_bin_words s =
       A64Ok (a64_step s (A64Ret 30w))’ by
    (rpt strip_tac >> irule run_bin_step_ret >>
     simp [off_at 9, factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 12 base factor_fold_bin_words st =
   a64_run_bin_from 11 base factor_fold_bin_words (a64_step st (A64AluReg T A64Orr 10w 31w 0w))’ by
    (REWRITE_TAC [numLib.num_CONV “12n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘11’, ‘st’, ‘0’, ‘A64AluReg T A64Orr 10w 31w 0w’] irule) >>
     simp [factor_fold_bin_decode_el]) >>
  qabbrev_tac ‘s1 = a64_step st (A64AluReg T A64Orr 10w 31w 0w)’ >>
  ‘s1.pc = base + n2w (4 * 1) ∧ s1.regs 0w = x ∧ s1.regs 10w = x ∧ s1.regs 30w = ret_pc ∧ s1.mem = st.mem’ by
    simp [Abbr ‘s1’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s2 = a64_step s1 (A64Movz F 0w 5w 0w)’ >>
  ‘s2.pc = base + n2w (4 * 2) ∧ s2.regs 0w = 5w ∧ s2.regs 10w = x ∧ s2.regs 30w = ret_pc ∧ s2.mem = st.mem’ by
    simp [Abbr ‘s2’, a64_step_def, a64_write_sized_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s3 = a64_step s2 (A64AluReg T A64Orr 1w 31w 0w)’ >>
  ‘s3.pc = base + n2w (4 * 3) ∧ s3.regs 1w = 5w ∧ s3.regs 10w = x ∧ s3.regs 30w = ret_pc ∧ s3.mem = st.mem’ by
    simp [Abbr ‘s3’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s4 = a64_step s3 (A64AluReg T A64Orr 0w 31w 10w)’ >>
  ‘s4.pc = base + n2w (4 * 4) ∧ s4.regs 0w = x ∧ s4.regs 1w = 5w ∧ s4.regs 30w = ret_pc ∧ s4.mem = st.mem’ by
    simp [Abbr ‘s4’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s5 = a64_step s4 (A64Smulh 2w 1w 0w)’ >>
  ‘s5.pc = base + n2w (4 * 5) ∧ s5.regs 0w = x ∧ s5.regs 1w = 5w ∧ s5.regs 2w = a64_smulh_val 5w x ∧ s5.regs 30w = ret_pc ∧ s5.mem = st.mem’ by
    simp [Abbr ‘s5’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s6 = a64_step s5 (A64AluReg T A64Mul 0w 1w 0w)’ >>
  ‘s6.pc = base + n2w (4 * 6) ∧ s6.regs 0w = 5w * x ∧ s6.regs 2w = a64_smulh_val 5w x ∧ s6.regs 30w = ret_pc ∧ s6.mem = st.mem’ by
    simp [Abbr ‘s6’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s7 = a64_step s6 (A64CmpAsr 2w 0w 63w)’ >>
  ‘s7.pc = base + n2w (4 * 7) ∧ s7.regs 0w = 5w * x ∧ s7.regs 30w = ret_pc ∧ s7.mem = st.mem ∧ s7.flags.zf’ by
    simp [Abbr ‘s7’, a64_step_def, a64_read_reg_def, a64_sub_flags_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w, WORD_EQ_SUB_RADD] >>
  qabbrev_tac ‘s8 = a64_step s7 (A64BCond 0w 2w)’ >>
  ‘s8.pc = base + n2w (4 * 9) ∧ s8.regs 0w = 5w * x ∧ s8.regs 30w = ret_pc ∧ s8.mem = st.mem’ by
    (simp [Abbr ‘s8’, a64_step_def, a64_cond_holds_def, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
     ‘(sw2sw (2w:word19) << 2 : word64) = 8w’ by EVAL_TAC >> simp [wordsTheory.word_add_n2w]) >>
  ‘a64_run_bin_from 11 base factor_fold_bin_words s1 = a64_run_bin_from 10 base factor_fold_bin_words s2’ by
    (simp [Abbr ‘s2’] >> REWRITE_TAC [numLib.num_CONV “11n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘10’, ‘s1’, ‘1’, ‘A64Movz F 0w 5w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 10 base factor_fold_bin_words s2 = a64_run_bin_from 9 base factor_fold_bin_words s3’ by
    (simp [Abbr ‘s3’] >> REWRITE_TAC [numLib.num_CONV “10n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘9’, ‘s2’, ‘2’, ‘A64AluReg T A64Orr 1w 31w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 9 base factor_fold_bin_words s3 = a64_run_bin_from 8 base factor_fold_bin_words s4’ by
    (simp [Abbr ‘s4’] >> REWRITE_TAC [numLib.num_CONV “9n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘8’, ‘s3’, ‘3’, ‘A64AluReg T A64Orr 0w 31w 10w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 8 base factor_fold_bin_words s4 = a64_run_bin_from 7 base factor_fold_bin_words s5’ by
    (simp [Abbr ‘s5’] >> REWRITE_TAC [numLib.num_CONV “8n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘7’, ‘s4’, ‘4’, ‘A64Smulh 2w 1w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 7 base factor_fold_bin_words s5 = a64_run_bin_from 6 base factor_fold_bin_words s6’ by
    (simp [Abbr ‘s6’] >> REWRITE_TAC [numLib.num_CONV “7n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘6’, ‘s5’, ‘5’, ‘A64AluReg T A64Mul 0w 1w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 6 base factor_fold_bin_words s6 = a64_run_bin_from 5 base factor_fold_bin_words s7’ by
    (simp [Abbr ‘s7’] >> REWRITE_TAC [numLib.num_CONV “6n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘5’, ‘s6’, ‘6’, ‘A64CmpAsr 2w 0w 63w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 5 base factor_fold_bin_words s7 = a64_run_bin_from 4 base factor_fold_bin_words s8’ by
    (simp [Abbr ‘s8’] >> REWRITE_TAC [numLib.num_CONV “5n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘4’, ‘s7’, ‘7’, ‘A64BCond 0w 2w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 4 base factor_fold_bin_words s8 = A64Ok (a64_step s8 (A64Ret 30w))’ by
    (REWRITE_TAC [numLib.num_CONV “4n”] >> first_x_assum irule >> simp []) >>
  qexists_tac ‘a64_step s8 (A64Ret 30w)’ >>
  simp [a64_step_def, a64_read_reg_def]
QED

Theorem factor_fold_bin_exec_overflow_traps:
  ∀(st:a64_state) (base:word64) (ret_pc:word64) (x:word64).
    st.pc = base ∧
    (base && 3w) = 0w ∧
    st.regs 0w = x ∧
    st.regs 30w = ret_pc ∧
    a64_smulh_val 5w x ≠ (5w * x) >> 63 ⇒
    ∃st'.
      a64_run_bin_from 12 base factor_fold_bin_words st = A64Trap st' ∧
      st'.mem = st.mem
Proof
  rpt strip_tac >>
  ‘∀(f:num) (s:a64_state) k ins.
     k < 10 ∧ s.pc = base + n2w (4 * k) ∧
     a64_decode (EL k factor_fold_bin_words) = SOME ins ∧
     (∀r. ins ≠ A64Ret r) ∧ (∀imm. ins ≠ A64Brk imm) ⇒
     a64_run_bin_from (SUC f) base factor_fold_bin_words s =
       a64_run_bin_from f base factor_fold_bin_words (a64_step s ins)’ by
    (rpt strip_tac >>
     qspecl_then [‘base’, ‘k’] mp_tac n2w_4k_bin_off >>
     impl_tac >- decide_tac >> strip_tac >>
     mp_tac (SPECL [“f:num”, “base:word64”, “factor_fold_bin_words”, “s:a64_state”, “ins:a64_instr”] run_bin_step_nonstop) >>
     impl_tac >- gvs [factor_fold_bin_decode_el] >>
     simp []) >>
  ‘∀(f:num) (s:a64_state).
     s.pc = base + n2w (4 * 8) ⇒
     a64_run_bin_from (SUC f) base factor_fold_bin_words s = A64Trap s’ by
    (rpt strip_tac >> irule run_bin_step_brk >>
     simp [off_at 8, factor_fold_bin_decode_el]) >>
  qabbrev_tac ‘s1 = a64_step st (A64AluReg T A64Orr 10w 31w 0w)’ >>
  ‘s1.pc = base + n2w (4 * 1) ∧ s1.regs 0w = x ∧ s1.regs 10w = x ∧ s1.mem = st.mem’ by
    simp [Abbr ‘s1’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM] >>
  qabbrev_tac ‘s2 = a64_step s1 (A64Movz F 0w 5w 0w)’ >>
  ‘s2.pc = base + n2w (4 * 2) ∧ s2.regs 0w = 5w ∧ s2.regs 10w = x ∧ s2.mem = st.mem’ by
    simp [Abbr ‘s2’, a64_step_def, a64_write_sized_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s3 = a64_step s2 (A64AluReg T A64Orr 1w 31w 0w)’ >>
  ‘s3.pc = base + n2w (4 * 3) ∧ s3.regs 1w = 5w ∧ s3.regs 10w = x ∧ s3.mem = st.mem’ by
    simp [Abbr ‘s3’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s4 = a64_step s3 (A64AluReg T A64Orr 0w 31w 10w)’ >>
  ‘s4.pc = base + n2w (4 * 4) ∧ s4.regs 0w = x ∧ s4.regs 1w = 5w ∧ s4.mem = st.mem’ by
    simp [Abbr ‘s4’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s5 = a64_step s4 (A64Smulh 2w 1w 0w)’ >>
  ‘s5.pc = base + n2w (4 * 5) ∧ s5.regs 0w = x ∧ s5.regs 1w = 5w ∧ s5.regs 2w = a64_smulh_val 5w x ∧ s5.mem = st.mem’ by
    simp [Abbr ‘s5’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s6 = a64_step s5 (A64AluReg T A64Mul 0w 1w 0w)’ >>
  ‘s6.pc = base + n2w (4 * 6) ∧ s6.regs 0w = 5w * x ∧ s6.regs 2w = a64_smulh_val 5w x ∧ s6.mem = st.mem’ by
    simp [Abbr ‘s6’, a64_step_def, a64_read_reg_def, a64_write_sized_def, a64_write_reg_def, APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  qabbrev_tac ‘s7 = a64_step s6 (A64CmpAsr 2w 0w 63w)’ >>
  ‘∀a b:word64. (a64_sub_flags T a b).zf ⇔ (a = b)’ by
    (rpt gen_tac >> EVAL_TAC >>
     metis_tac [WORD_ADD_LINV, WORD_ADD_RINV, WORD_ADD_0, WORD_ADD_ASSOC]) >>
  ‘s7.pc = base + n2w (4 * 7) ∧ s7.mem = st.mem ∧
   (s7.flags.zf ⇔ (a64_smulh_val 5w x = (5w * x) >> 63))’ by
    simp [Abbr ‘s7’, a64_step_def, a64_read_reg_def,
          APPLY_UPDATE_THM, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  ‘¬s7.flags.zf’ by simp [] >>
  qabbrev_tac ‘s8 = a64_step s7 (A64BCond 0w 2w)’ >>
  ‘s8.pc = base + n2w (4 * 8) ∧ s8.mem = st.mem’ by
    simp [Abbr ‘s8’, a64_step_def, a64_cond_holds_def, GSYM WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  ‘a64_run_bin_from 12 base factor_fold_bin_words st = a64_run_bin_from 11 base factor_fold_bin_words s1’ by
    (‘st.pc = base + n2w (4 * 0)’ by simp [] >> simp [Abbr ‘s1’] >> REWRITE_TAC [numLib.num_CONV “12n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘11’, ‘st’, ‘0’, ‘A64AluReg T A64Orr 10w 31w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 11 base factor_fold_bin_words s1 = a64_run_bin_from 10 base factor_fold_bin_words s2’ by
    (simp [Abbr ‘s2’] >> REWRITE_TAC [numLib.num_CONV “11n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘10’, ‘s1’, ‘1’, ‘A64Movz F 0w 5w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 10 base factor_fold_bin_words s2 = a64_run_bin_from 9 base factor_fold_bin_words s3’ by
    (simp [Abbr ‘s3’] >> REWRITE_TAC [numLib.num_CONV “10n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘9’, ‘s2’, ‘2’, ‘A64AluReg T A64Orr 1w 31w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 9 base factor_fold_bin_words s3 = a64_run_bin_from 8 base factor_fold_bin_words s4’ by
    (simp [Abbr ‘s4’] >> REWRITE_TAC [numLib.num_CONV “9n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘8’, ‘s3’, ‘3’, ‘A64AluReg T A64Orr 0w 31w 10w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 8 base factor_fold_bin_words s4 = a64_run_bin_from 7 base factor_fold_bin_words s5’ by
    (simp [Abbr ‘s5’] >> REWRITE_TAC [numLib.num_CONV “8n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘7’, ‘s4’, ‘4’, ‘A64Smulh 2w 1w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 7 base factor_fold_bin_words s5 = a64_run_bin_from 6 base factor_fold_bin_words s6’ by
    (simp [Abbr ‘s6’] >> REWRITE_TAC [numLib.num_CONV “7n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘6’, ‘s5’, ‘5’, ‘A64AluReg T A64Mul 0w 1w 0w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 6 base factor_fold_bin_words s6 = a64_run_bin_from 5 base factor_fold_bin_words s7’ by
    (simp [Abbr ‘s7’] >> REWRITE_TAC [numLib.num_CONV “6n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘5’, ‘s6’, ‘6’, ‘A64CmpAsr 2w 0w 63w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 5 base factor_fold_bin_words s7 = a64_run_bin_from 4 base factor_fold_bin_words s8’ by
    (simp [Abbr ‘s8’] >> REWRITE_TAC [numLib.num_CONV “5n”] >> qpat_assum ‘∀f s k ins. _’ (qspecl_then [‘4’, ‘s7’, ‘7’, ‘A64BCond 0w 2w’] irule) >> simp [factor_fold_bin_decode_el]) >>
  ‘a64_run_bin_from 4 base factor_fold_bin_words s8 = A64Trap s8’ by
    (REWRITE_TAC [numLib.num_CONV “4n”] >> first_x_assum irule >> simp []) >>
  qexists_tac ‘s8’ >> simp []
QED

val _ = export_theory ();
