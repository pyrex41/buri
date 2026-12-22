open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory AtlasSourceTheory AtlasSourceParseTheory
     AtlasAffineTheory AtlasTreeTheory AtlasRowsTheory AtlasProgramTheory;
val _ = new_theory "AtlasHistory";

(* A history lists the immediate caller first. Each caller must itself
   have the remaining suffix as its history, down to the empty root. *)
Definition callerEdge_def:
 (callerEdge [] key name = F) ∧
 (callerEdge ((k,f,ps,b,calls)::rs) key name =
    if key = k then MEM name calls else callerEdge rs key name)
End
Definition hasRecord_def:
 (hasRecord VNil k h = F) ∧
 (hasRecord (VCons record rest) k h =
    (record = VCons k (VCons h VNil) ∨ hasRecord rest k h)) ∧
 (hasRecord _ _ _ = F)
End
Definition linked_def:
 linked env parent key ⇔
   case resolveRow key env of
     NONE => F
   | SOME (name,n) => callerEdge env parent name
End
Definition ancestry_def:
 (ancestry env root ws key VNil ⇔ key = root) ∧
 (ancestry env root ws key (VCons parent h) ⇔
    key ≠ root ∧ hasRecord ws parent h ∧ linked env parent key ∧
    ancestry env root ws parent h) ∧
 (ancestry _ _ _ _ _ ⇔ F)
End
Definition paths_def:
 (paths env root ws VNil ⇔ T) ∧
 (paths env root ws (VCons (VCons key (VCons h VNil)) rest) ⇔
    ancestry env root ws key h ∧ paths env root ws rest) ∧
 (paths _ _ _ _ ⇔ F)
End
Definition historyCheck_def:
 historyCheck ir cert tape ⇔
  case (OPTION_MAP numbers (formsN ir),OPTION_MAP numbers (formsN cert),
        OPTION_MAP numbers (formsN tape)) of
   (SOME (VCons root (VCons rows VNil)),
    SOME (VCons tag (VCons name (VCons cs VNil))), SOME ws) =>
     (case rowPairs rows cs of NONE => F | SOME env =>
       hasRecord ws root VNil ∧ paths env root ws ws)
  | _ => F
End
Theorem ancestry_reachable:
 ∀h env root ws key. ancestry env root ws key h ⇒
    relation$RTC (linked env) root key
Proof
 Induct >> rw [ancestry_def] >> metis_tac [relationTheory.RTC_RULES_RIGHT1]
QED
Theorem recorded_reachable:
 ∀env root ws records. paths env root ws records ⇒
   ∀key h. hasRecord records key h ⇒ relation$RTC (linked env) root key
Proof
 ho_match_mp_tac paths_ind >> rw [paths_def,hasRecord_def] >>
 metis_tac [ancestry_reachable]
QED
(* The cc.pattern and cc.pats cases are checked against the declarations
   of this specification. Quoted data is opaque to the pattern grammar. *)
Definition keyPattern_def:
 (keyPattern (VSym h) ⇔ h = t "hole") ∧
 (keyPattern (VCons (VSym q) (VCons v VNil)) ⇔ q = t "q") ∧
 (keyPattern (VCons (VSym s) (VCons a (VCons b VNil))) ⇔
     s = t "shape" ∧ keyPattern a ∧ keyPattern b) ∧
 (keyPattern _ ⇔ F)
End
Definition patternArity_def:
 (patternArity VNil = SOME 0) ∧
 (patternArity (VCons a more) =
    if keyPattern a then OPTION_MAP SUC (patternArity more) else NONE) ∧
 (patternArity _ = NONE)
End
Definition declaredKey_def:
 (declaredKey ds (VCons (VSym f) (VCons ps VNil)) ⇔
    case patternArity ps of SOME n => MEM (f,n) ds | NONE => F) ∧
 (declaredKey _ _ ⇔ F)
End
Definition typedTape_def:
 (typedTape ds VNil ⇔ T) ∧
 (typedTape ds (VCons (VCons k (VCons h VNil)) rest) ⇔
    declaredKey ds k ∧ typedTape ds rest) ∧
 (typedTape _ _ ⇔ F)
End
Definition keyCheck_def:
 keyCheck src tape ⇔
   case (OPTION_MAP numbers (formsN src), OPTION_MAP numbers (formsN tape)) of
    (SOME (VCons defs (VCons s VNil)), SOME ws) =>
      (case declared defs of SOME ds => typedTape ds ws | NONE => F)
   | _ => F
End
Theorem recorded_declared:
 ∀ds records. typedTape ds records ⇒
   ∀key h. hasRecord records key h ⇒ declaredKey ds key
Proof
 ho_match_mp_tac typedTape_ind >> rw [typedTape_def,hasRecord_def] >> metis_tac []
QED
fun bytes path =
 let val f = BinIO.openIn ("candidate/" ^ path)
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val src = bytes "input.atlas";
val ir = bytes "program.ir";
val cert = bytes "program.cert";
val tape = bytes "program.tape";
val _ = save_thm ("candidate_history",prove(
 “keyCheck ^src ^tape ∧ historyCheck ^ir ^cert ^tape”, EVAL_TAC));
val _ = export_theory();
