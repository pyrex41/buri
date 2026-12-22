load "stringSyntax";
load "AtlasDerivationTheory";
open AtlasDerivationTheory;
open AtlasHistoryTheory AtlasBundleTheory;
open AtlasArgumentsTheory buriKLValueTheory;
open HolKernel Parse boolLib bossLib AtlasRowsTheory AtlasProgramTheory;
val _ = let
  fun read path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  fun bytes path = read ("candidate/" ^ path)
  val src = bytes "input.atlas"
  val core = bytes "program.core"
  val ir = bytes "program.ir"
  val cert = bytes "program.cert"
  val dst = bytes "program.kl"
  val pr = bytes "program.proof"
  val tape = bytes "program.tape"
  fun exact name expected =
    let val th = DB.fetch "AtlasDerivation" name
    in if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
          andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
       then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
       else raise Fail ("candidate theorem mismatch " ^ name)
    end
  val _ = if null (DB.axioms "AtlasDerivation") then () else raise Fail "AtlasDerivation axioms"

  val _ = exact "replay_validated_semantics" “∀src core ir proof tape cert dst.
   replayProof core ir proof tape ∧ sameCore src core ∧
   specializes src ir cert ∧ validatesRows ir cert dst ⇒
   (∃entry rows tag key proofs.
      OPTION_MAP numbers (formsN ir) = SOME (VCons entry (VCons rows VNil)) ∧
      OPTION_MAP numbers (formsN proof) =
        SOME (VCons tag (VCons key (VCons proofs VNil))) ∧
      tag = atomV "atlas-v3" ∧ key = entry ∧
      reconstructed core tape rows proofs) ∧
   ∀x. invokeRows (wireDefs dst) x = interpretSpec src x”
  val _ = exact "reconstructed_unique" “∀core tape rs ps rs' ps'.
  reconstructed core tape rs ps ∧ reconstructed core tape rs' ps' ⇒
  rs = rs' ∧ ps = ps'”
  val _ = exact "replay_head" “∀ds f ps h rest rows proofs.
  rebuildReplay ds (VCons (packV [packV [f;ps];h]) rest) = SOME (rows,proofs) ⇒
  ∃args body p rs qs.
    selectReplay ds f ps
      (if roomReplay ds h then VCons (packV [f;ps]) h else VNil) =
        SOME (args,body,p) ∧
    rows = VCons (packV [packV [f;ps];args;body]) rs ∧
    proofs = VCons p qs ∧ rebuildReplay ds rest = SOME (rs,qs)”
  val _ = exact "replayed_bundle"
    “(canonicalForm ^core ∧ canonicalForm ^pr ∧ canonicalForm ^tape ∧
      replayProof ^core ^ir ^pr ^tape) ∧
     (canonicalForm ^src ∧ canonicalForm ^ir ∧ canonicalForm ^cert ∧
       canonicalForm ("(" ++ ^dst ++ ")") ∧ envelope ^ir ^pr ^tape) ∧
      argumentContract ^src ^ir ∧
      (keyCheck ^src ^tape ∧ historyCheck ^ir ^cert ^tape) ∧
      parameterCheck ^core ^ir ∧ sameCore ^src ^core ∧
      ∀x. integerResult (interpretSpec ^src x) ∧
          invokeCore ^core (fixedInput ^src) x = interpretSpec ^src x ∧
          invokeRows (wireDefs ^dst) x = interpretSpec ^src x”
  val _ = prove (“¬flatTape (packV [packV [
    packV [atomV "f";packV [atomV "hole"]];
    packV [packV [atomV "f";packV [packV [atomV "shape";atomV "hole";atomV "hole"]]]]]])”,
    EVAL_TAC)
  val ac = read "artifact/program.core"
  val ai = read "artifact/program.ir"
  val ap = read "artifact/program.proof"
  val aw = read "artifact/program.tape"
  val _ = prove (“replayProof ^ac ^ai ^ap ^aw”, EVAL_TAC)
  val tc = read "tree/program.core"
  val ti = read "tree/program.ir"
  val tp = read "tree/program.proof"
  val tw = read "tree/program.tape"
  val _ = prove (“replayProof ^tc ^ti ^tp ^tw”, EVAL_TAC)
  fun reject name i p =
    let val _ = prove (“envelope ^i ^p ^tw ∧ ¬replayProof ^tc ^i ^p ^tw”, EVAL_TAC)
    in print ("PASS rejected " ^ name ^ "\n") end
  val _ = reject "proof leaf" ti (read "bad-leaf.proof")
  val _ = reject "branch decision" ti (read "bad-branch.proof")
  val _ = reject "proof child order" ti (read "bad-order.proof")
  val _ = reject "edge reason" (read "bad-reason.ir") tp
in print "PASS derivation audit\n" end;
