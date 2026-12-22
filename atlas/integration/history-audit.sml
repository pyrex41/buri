load "stringSyntax";
load "AtlasHistoryTheory";
open HolKernel Parse boolLib bossLib AtlasHistoryTheory AtlasProgramTheory;
val _ = let
  fun bytes path =
    let val f = BinIO.openIn path
    in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end
  val src = bytes "candidate/input.atlas"
  val ir = bytes "candidate/program.ir"
  val cert = bytes "candidate/program.cert"
  val tape = bytes "candidate/program.tape"
  val tree = bytes "tree/program.ir"
  val tc = bytes "tree/program.cert"
  val tp = bytes "tree/program.proof"
  val bad = bytes "bad-history.tape"
  fun exact name expected =
    let val th = DB.fetch "AtlasHistory" name
    in if aconv (concl th) expected andalso null (hyp th) andalso null (free_vars (concl th))
          andalso null (DB.axioms "AtlasHistory")
          andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th))
       then (print_thm th; print ("\nPASS " ^ name ^ "\n"))
       else raise Fail name
    end
  val _ = exact "recorded_reachable" “∀env root ws records. paths env root ws records ⇒
      ∀key h. hasRecord records key h ⇒ relation$RTC (linked env) root key”
  val _ = exact "recorded_declared" “∀ds records. typedTape ds records ⇒
      ∀key h. hasRecord records key h ⇒ declaredKey ds key”
  val _ = exact "candidate_history" “keyCheck ^src ^tape ∧ historyCheck ^ir ^cert ^tape”
  val _ = prove (“keyCheck "(((main (p x) x)) ())" "(((main ((shape hole (q z)) hole)) ()))" ∧
                  ¬keyCheck "(((main (p x) x)) ())" "(((main (hole)) ()))" ∧
                  ¬keyCheck "(((main (p x) x)) ())" "(((main (bad hole)) ()))" ∧
                  ¬keyCheck "(((main (p x) x)) ())" "(((other (hole hole)) ()))"”, EVAL_TAC)
  val good = bytes "tree/program.tape"
  val _ = prove (“historyCheck ^tree ^tc ^good ∧ envelope ^tree ^tp ^bad ∧
                   ¬historyCheck ^tree ^tc ^bad”, EVAL_TAC)
in print "PASS history audit\n" end;
