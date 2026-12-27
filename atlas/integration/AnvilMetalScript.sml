(* Single composed end-to-end metal theorems joining Bridge 1 (AnvilFactorTheory
   over exact raw spec.kl / residual.kl bytes) and Bridge 2 (AnvilArm64ValTheory
   over exact word32 ARM64 machine-code sequences) through the unified
   buriShen0ValBridgeTheory refinement relation over buriKLValue$value. *)
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory wordsTheory integer_wordTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLMetatheoryTheory
     buriKLExamplesTheory AnvilParseTheory AnvilBaseTheory AnvilStepLib
     AnvilFactorTheory
     buriShen0ValueTheory buriShen0MemTheory buriShen0HeapTheory
     buriShen0ValBridgeTheory
     buriShen0BytecodeTheory buriA64Theory buriShen0EncodeArmTheory
     buriShen0Arm64JitTheory AnvilArm64ValTheory;

val _ = new_theory "AnvilMetal";

val _ = Feedback.set_trace "HolSatLib_warn" 0;

val spec = bytes "spec.kl";
val res = bytes "residual.kl";

Theorem factor_fold_spec_exact:
  ∀z. run1 ^spec "factor-fold" z =
      SOME (VDone [] (Normal (buriKLValue$VNum (buriKLSyntax$NInt (5 * z)))))
Proof
  gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC
QED

Theorem factor_expr_spec_exact:
  ∀a b c. run3 ^spec "factor-expr" a b c =
          SOME (VDone [] (Normal (buriKLValue$VNum (buriKLSyntax$NInt (a * (b + c))))))
Proof
  rpt gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC
QED

Theorem anvil_metal_factor_fold:
  ∀(h:s0_heap) (st:a64_state) (base:word64) (ret_pc:word64) (x:word64).
    fix_fits x ∧
    fix_fits (5w * x) ∧
    w2i (5w * x) = 5 * w2i x ∧
    st.pc = base ∧
    (base && 3w) = 0w ∧
    st.regs 0w = vfix x ∧
    st.regs 30w = ret_pc ⇒
    ∃st' (v:buriKLValue$value).
      a64_run_words 8 factor_fold_arm64_words st = SOME st' ∧
      st'.pc = ret_pc ∧
      st'.mem = st.mem ∧
      st'.regs 0w = vfix (5w * x) ∧
      v = buriKLValue$VNum (buriKLSyntax$NInt (5 * w2i x)) ∧
      buri_val_rel h (st'.regs 0w) v ∧
      run1 ^spec "factor-fold" (w2i x) = SOME (VDone [] (Normal v)) ∧
      run1 ^res "factor-fold" (w2i x) = run1 ^spec "factor-fold" (w2i x)
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc = <| pc := 0; regs := (λr. st.regs (n2w r));
                       heap := h with mem := read_u64 st.mem |>’ >>
  qabbrev_tac ‘env = (λn:num. buriShen0Heap$VNum (buriShen0Heap$NInt (w2i x)))’ >>
  mp_tac (Q.SPECL [‘bc’, ‘st’, ‘env’, ‘x’] factor_fold_arm64_refines) >>
  impl_tac
  >- simp [Abbr ‘bc’, Abbr ‘env’, arm64_state_rel_def] >>
  strip_tac >>
  qexists_tac ‘s'’ >>
  qexists_tac ‘buriKLValue$VNum (buriKLSyntax$NInt (5 * w2i x))’ >>
  gvs [factor_fold_spec_exact] >>
  conj_tac
  >- (‘buri_val_rel h (vfix (5w * x))
        (buriKLValue$VNum (buriKLSyntax$NInt (w2i (5w * x))))’ by
        (irule buri_val_rel_fixnum >> simp []) >>
      gvs [])
  >- (mp_tac (CONJUNCT2 (SPEC “w2i (x:word64)” anvil_factor_fold)) >>
      simp [factor_fold_spec_exact])
QED

Theorem anvil_metal_factor_expr:
  ∀(h:s0_heap) (st:a64_state) (base:word64) (ret_pc:word64) (a b c:word64).
    fix_fits a ∧
    fix_fits b ∧
    fix_fits c ∧
    fix_fits (b + c) ∧
    fix_fits (a * (b + c)) ∧
    w2i (a * (b + c)) = w2i a * (w2i b + w2i c) ∧
    st.pc = base ∧
    (base && 3w) = 0w ∧
    st.regs 0w = vfix a ∧
    st.regs 1w = vfix b ∧
    st.regs 2w = vfix c ∧
    st.regs 30w = ret_pc ⇒
    ∃st' (v:buriKLValue$value).
      a64_run_words 8 factor_expr_arm64_words st = SOME st' ∧
      st'.pc = ret_pc ∧
      st'.mem = st.mem ∧
      st'.regs 0w = vfix (a * (b + c)) ∧
      v = buriKLValue$VNum (buriKLSyntax$NInt (w2i a * (w2i b + w2i c))) ∧
      buri_val_rel h (st'.regs 0w) v ∧
      run3 ^spec "factor-expr" (w2i a) (w2i b) (w2i c) = SOME (VDone [] (Normal v)) ∧
      run3 ^res "factor-expr" (w2i a) (w2i b) (w2i c) =
        run3 ^spec "factor-expr" (w2i a) (w2i b) (w2i c)
Proof
  rpt strip_tac >>
  qabbrev_tac ‘bc = <| pc := 0; regs := (λr. st.regs (n2w r));
                       heap := h with mem := read_u64 st.mem |>’ >>
  qabbrev_tac ‘env = (λn:num.
    if n = 0 then buriShen0Heap$VNum (buriShen0Heap$NInt (w2i a))
    else if n = 1 then buriShen0Heap$VNum (buriShen0Heap$NInt (w2i b))
    else buriShen0Heap$VNum (buriShen0Heap$NInt (w2i c)))’ >>
  mp_tac (Q.SPECL [‘bc’, ‘st’, ‘env’, ‘a’, ‘b’, ‘c’] factor_expr_arm64_refines) >>
  impl_tac
  >- simp [Abbr ‘bc’, Abbr ‘env’, arm64_state_rel_def] >>
  strip_tac >>
  qexists_tac ‘s'’ >>
  qexists_tac ‘buriKLValue$VNum (buriKLSyntax$NInt (w2i a * (w2i b + w2i c)))’ >>
  gvs [factor_expr_spec_exact] >>
  conj_tac
  >- (‘buri_val_rel h (vfix (a * (b + c)))
        (buriKLValue$VNum (buriKLSyntax$NInt (w2i (a * (b + c)))))’ by
        (irule buri_val_rel_fixnum >> simp []) >>
      gvs [])
  >- (mp_tac (CONJUNCT2 (SPECL [“w2i (a:word64)”, “w2i (b:word64)”, “w2i (c:word64)”] anvil_factor_expr)) >>
      simp [factor_expr_spec_exact])
QED

val _ = export_theory ();
