open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory AnvilBaseTheory AnvilStepLib;
val _ = new_theory "AnvilFactor";

Definition run1_def:
  run1 bytes fnName x =
    OPTION_MAP (λds. go 60 (installDefs ds (call fnName [example_int x])) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

Definition run3_def:
  run3 bytes fnName a b c =
    OPTION_MAP (λds. go 60 (installDefs ds (call fnName [example_int a; example_int b; example_int c])) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

Definition factorRun_def:
  factorRun bytes x = run1 bytes "factor-fold" x
End

Definition runDef1_def:
  runDef1 name (f,ps,e) x =
    go 60 (ELet (t "installed") (EDefun f ps e) (call name [example_int x])) w0
End

Definition runDef3_def:
  runDef3 name (f,ps,e) a b c =
    go 60 (ELet (t "installed") (EDefun f ps e) (call name [example_int a; example_int b; example_int c])) w0
End

Definition hopChain1_def:
  (hopChain1 name s e [] ⇔ (s = e)) ∧
  (hopChain1 name s e ((a,b)::hs) ⇔
    (s = a) ∧ (∀x. runDef1 name b x = runDef1 name a x) ∧ hopChain1 name b e hs)
End

Definition hopChain3_def:
  (hopChain3 name s e [] ⇔ (s = e)) ∧
  (hopChain3 name s e ((a,b)::hs) ⇔
    (s = a) ∧ (∀a' b' c'. runDef3 name b a' b' c' = runDef3 name a a' b' c') ∧ hopChain3 name b e hs)
End

Theorem hops1_chain_equiv:
  ∀hs name s e. hopChain1 name s e hs ⇒ ∀x. runDef1 name e x = runDef1 name s x
Proof
  Induct_on ‘hs’ >> rpt strip_tac
  >- fs [hopChain1_def]
  >> Cases_on ‘h’ >> fs [hopChain1_def] >> metis_tac []
QED

Theorem hops3_chain_equiv:
  ∀hs name s e. hopChain3 name s e hs ⇒ ∀a b c. runDef3 name e a b c = runDef3 name s a b c
Proof
  Induct_on ‘hs’ >> rpt strip_tac
  >- fs [hopChain3_def]
  >> Cases_on ‘h’ >> fs [hopChain3_def] >> metis_tac []
QED

val spec = bytes "spec.kl";
val res = bytes "residual.kl";

fun hasDef bytesTm nm =
  let
    val nmTm = stringSyntax.fromMLstring nm
    val th = EVAL “OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^bytesTm)) parseDefsN) (findDef ^nmTm)”
  in
    optionSyntax.is_some (rhs (concl th))
  end;

val _ =
  if hasDef spec "factor-fold" then
    let val _ = save_thm ("anvil_factor_fold", prove(
      “∀x. (case run1 ^spec "factor-fold" x of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
           run1 ^res "factor-fold" x = run1 ^spec "factor-fold" x”,
      gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC))
    in () end
  else ();

val _ =
  if hasDef spec "factor-expr" then
    let val _ = save_thm ("anvil_factor_expr", prove(
      “∀a b c. (case run3 ^spec "factor-expr" a b c of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
               run3 ^res "factor-expr" a b c = run3 ^spec "factor-expr" a b c”,
      rpt gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC))
    in () end
  else ();

val _ =
  if hasDef spec "factor-comm" then
    let val _ = save_thm ("anvil_factor_comm", prove(
      “∀a b c. (case run3 ^spec "factor-comm" a b c of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
               run3 ^res "factor-comm" a b c = run3 ^spec "factor-comm" a b c”,
      rpt gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC))
    in () end
  else ();

fun verifyHops certBytes nm thmPrefix is3 =
  let
    val nmTm = stringSyntax.fromMLstring nm
    val hopsTh = EVAL “parseTargetHops ^nmTm ^certBytes”
    val specDefTh = EVAL “OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef ^nmTm)”
    val resDefTh = EVAL “OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef ^nmTm)”
    val hopsTm =
      case total (optionSyntax.dest_some o rhs o concl) hopsTh of
        SOME tm => tm
      | NONE => raise Fail ("failed to parse cert.kl hops for " ^ nm)
    val specDefTm =
      case total (optionSyntax.dest_some o rhs o concl) specDefTh of
        SOME d => d
      | NONE => raise Fail ("failed to parse spec.kl def for " ^ nm)
    val resDefTm =
      case total (optionSyntax.dest_some o rhs o concl) resDefTh of
        SOME d => d
      | NONE => raise Fail ("failed to parse residual.kl def for " ^ nm)
    val (goal, defTh, eqTh) =
      if is3 then
        (“hopChain3 ^nmTm ^specDefTm ^resDefTm ^hopsTm”, hopChain3_def, hops3_chain_equiv)
      else
        (“hopChain1 ^nmTm ^specDefTm ^resDefTm ^hopsTm”, hopChain1_def, hops1_chain_equiv)
    val chainTh = prove(
      goal,
      REWRITE_TAC [defTh] >>
      rpt conj_tac >>
      (REFL_TAC ORELSE (rpt gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC)))
    val _ = save_thm (thmPrefix ^ "_hops_ok", chainTh)
    val _ = save_thm (thmPrefix ^ "_hops_equiv", MATCH_MP eqTh chainTh)
  in () end;

val _ =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
    let
      val certBytes = bytes "cert.kl"
      val _ = if hasDef spec "factor-expr" then verifyHops certBytes "factor-expr" "anvil_factor_expr" true else ()
      val _ = if hasDef spec "factor-comm" then verifyHops certBytes "factor-comm" "anvil_factor_comm" true else ()
      val _ = if hasDef spec "factor-fold" then verifyHops certBytes "factor-fold" "anvil_factor_fold" false else ()
    in () end
  else ();

val _ = export_theory();
