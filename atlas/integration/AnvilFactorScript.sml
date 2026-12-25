open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory;
val _ = new_theory "AnvilFactor";

(* Parse unsigned and signed decimal literals before calling Buri's KLambda parser. *)
Definition decimal_def:
  decimal (ds:num list) =
    FOLDL (λn d. 10*n+(d-48)) 0 ds
End

Definition numbers_def:
  (numbers (VCons a b) = VCons (numbers a) (numbers b)) ∧
  (numbers (VSym s) =
    case s of
      [] => VSym []
    | c::cs =>
        if c = 45 ∧ cs ≠ [] ∧ EVERY (λd. 48 ≤ d ∧ d ≤ 57) cs
        then VNum (NInt (-( &(decimal cs) )))
        else if EVERY (λd. 48 ≤ d ∧ d ≤ 57) (c::cs)
        then VNum (NInt (&(decimal (c::cs))))
        else VSym (c::cs)) ∧
  (numbers v = v)
End

Definition installDefs_def:
  (installDefs [] body = body) ∧
  (installDefs ((f,ps,e)::ds) body =
    ELet (t "installed") (EDefun f ps e) (installDefs ds body))
End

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

Definition parseDefForm_def:
  parseDefForm v =
    case buriKLParse$parse [] (numbers v) of
      SOME (EDefun f ps e) => SOME (f,ps,e)
    | _ => NONE
End

Definition parseHopList_def:
  (parseHopList VNil = SOME []) ∧
  (parseHopList (VCons (VCons (VSym p) (VCons (VSym _) (VCons a (VCons b VNil)))) rest) =
    if p = of_string "hop" then
      case (parseDefForm a, parseDefForm b, parseHopList rest) of
        (SOME da, SOME db, SOME hs) => SOME ((da,db)::hs)
      | _ => NONE
    else NONE) ∧
  (parseHopList _ = NONE)
End

Definition findTargetHops_def:
  (findTargetHops nm VNil = NONE) ∧
  (findTargetHops nm (VCons (VCons (VSym tg) (VCons (VSym fn) hops)) rest) =
    if tg = of_string "target" ∧ fn = of_string nm
    then parseHopList hops
    else findTargetHops nm rest) ∧
  (findTargetHops nm (VCons _ rest) = findTargetHops nm rest) ∧
  (findTargetHops _ _ = NONE)
End

Definition parseTargetHops_def:
  parseTargetHops nm bytes =
    case formsListN bytes of
      SOME (VCons (VCons (VSym hdr) targets) VNil) =>
        if hdr = of_string "cert-v1" then findTargetHops nm targets else NONE
    | _ => NONE
End

fun bytes path =
  let val f = BinIO.openIn path
  in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;

val spec = bytes "spec.kl";
val res = bytes "residual.kl";

Definition findDef_def:
  (findDef nm [] = NONE) ∧
  (findDef nm ((f,ps,e)::ds) =
    if f = of_string nm then SOME (f,ps,e) else findDef nm ds)
End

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

fun verifyHops1 certBytes nm thmPrefix =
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
    val chainTh = prove(
      “hopChain1 ^nmTm ^specDefTm ^resDefTm ^hopsTm”,
      REWRITE_TAC [hopChain1_def] >>
      rpt conj_tac >>
      (REFL_TAC ORELSE (gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC)))
    val _ = save_thm (thmPrefix ^ "_hops_ok", chainTh)
    val _ = save_thm (thmPrefix ^ "_hops_equiv", MATCH_MP hops1_chain_equiv chainTh)
  in () end;

fun verifyHops3 certBytes nm thmPrefix =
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
    val chainTh = prove(
      “hopChain3 ^nmTm ^specDefTm ^resDefTm ^hopsTm”,
      REWRITE_TAC [hopChain3_def] >>
      rpt conj_tac >>
      (REFL_TAC ORELSE (rpt gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC)))
    val _ = save_thm (thmPrefix ^ "_hops_ok", chainTh)
    val _ = save_thm (thmPrefix ^ "_hops_equiv", MATCH_MP hops3_chain_equiv chainTh)
  in () end;

val _ =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
    let
      val certBytes = bytes "cert.kl"
      val _ = if hasDef spec "factor-expr" then verifyHops3 certBytes "factor-expr" "anvil_factor_expr" else ()
      val _ = if hasDef spec "factor-comm" then verifyHops3 certBytes "factor-comm" "anvil_factor_comm" else ()
      val _ = if hasDef spec "factor-fold" then verifyHops1 certBytes "factor-fold" "anvil_factor_fold" else ()
    in () end
  else ();

val _ = export_theory();
