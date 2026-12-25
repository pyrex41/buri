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

Definition factorRun_def:
  factorRun bytes x =
    OPTION_MAP (λds. go 60 (installDefs ds (call "factor-fold" [example_int x])) w0)
     (OPTION_BIND (OPTION_MAP numbers (formsListN bytes)) parseDefsN)
End

Definition runDef_def:
  runDef (f,ps,e) x =
    go 60 (ELet (t "installed") (EDefun f ps e) (call "factor-fold" [example_int x])) w0
End

Definition hopChain_def:
  (hopChain s e [] ⇔ (s = e)) ∧
  (hopChain s e ((a,b)::hs) ⇔
    (s = a) ∧ (∀x. runDef b x = runDef a x) ∧ hopChain b e hs)
End

Theorem hops_chain_equiv:
  ∀hs s e. hopChain s e hs ⇒ ∀x. runDef e x = runDef s x
Proof
  Induct_on ‘hs’ >> rpt strip_tac
  >- fs [hopChain_def]
  >> Cases_on ‘h’ >> fs [hopChain_def] >> metis_tac []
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

val _ = save_thm ("anvil_factor_fold", prove(
  “∀x. (case factorRun ^spec x of SOME (VDone [] (Normal (VNum (NInt z)))) => T | _ => F) ∧
       factorRun ^res x = factorRun ^spec x”,
  gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC));

Definition findDef_def:
  (findDef nm [] = NONE) ∧
  (findDef nm ((f,ps,e)::ds) =
    if f = of_string nm then SOME (f,ps,e) else findDef nm ds)
End

val _ =
  if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
    let
      val certBytes = bytes "cert.kl"
      val hopsTh = EVAL “parseTargetHops "factor-fold" ^certBytes”
      val specDefTh = EVAL “OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "factor-fold")”
      val resDefTh = EVAL “OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "factor-fold")”
      val hopsTm =
        case total (optionSyntax.dest_some o rhs o concl) hopsTh of
          SOME tm => tm
        | NONE => raise Fail "failed to parse cert.kl hops for factor-fold"
      val specDefTm =
        case total (optionSyntax.dest_some o rhs o concl) specDefTh of
          SOME d => d
        | NONE => raise Fail "failed to parse spec.kl def for factor-fold"
      val resDefTm =
        case total (optionSyntax.dest_some o rhs o concl) resDefTh of
          SOME d => d
        | NONE => raise Fail "failed to parse residual.kl def for factor-fold"
      val chainTh = prove(
        “hopChain ^specDefTm ^resDefTm ^hopsTm”,
        REWRITE_TAC [hopChain_def] >>
        rpt conj_tac >>
        (REFL_TAC ORELSE (gen_tac >> EVAL_TAC >> simp [] >> intLib.ARITH_TAC)))
      val _ = save_thm ("anvil_factor_hops_ok", chainTh)
      val _ = save_thm ("anvil_factor_hops_equiv", MATCH_MP hops_chain_equiv chainTh)
    in () end
  else ();

val _ = export_theory();
