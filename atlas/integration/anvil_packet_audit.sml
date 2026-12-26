load "AnvilStepLib";
load "AnvilPacketTheory";
open HolKernel Parse boolLib bossLib AnvilPacketTheory buriObservationTheory
  buriKLSyntaxTheory buriKLValueTheory integerTheory optionTheory
  AnvilParseTheory AnvilBaseTheory AnvilStepLib;
val _ = let
  val spec = bytes "spec.kl"
  val res = bytes "residual.kl"
  val th = DB.fetch "AnvilPacket" "anvil_packet_handle_frame"
  val expected =
    “∀xs. EVERY fo_val xs ⇒
       ∃k_s k_r.
         packetRun k_s ^spec (kl_list xs) =
           SOME (VDone [] (case xs of [] => Error (XPrim PHd) | h::_ => Normal h)) ∧
         packetRun k_r ^res (kl_list xs) = packetRun k_s ^spec (kl_list xs)”
  val _ = if clean_thm "AnvilPacket" th expected
          then () else raise Fail "anvil packet theorem mismatch"
  val _ =
    if OS.FileSys.access ("cert.kl", [OS.FileSys.A_READ]) then
      let
        val certBytes = bytes "cert.kl"
        val hth = DB.fetch "AnvilPacket" "anvil_packet_hops_ok"
        val hexp =
          “∃d_s d_r.
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^spec)) parseDefsN) (findDef "handle-frame") = SOME d_s ∧
             OPTION_BIND (OPTION_BIND (OPTION_MAP numbers (formsListN ^res)) parseDefsN) (findDef "handle-frame") = SOME d_r ∧
             parseTargetHops "handle-frame" ^certBytes = SOME [(d_s, d_r)]”
      in
        if clean_thm "AnvilPacket" hth hexp
        then () else raise Fail "anvil packet hops theorem mismatch"
      end
    else ()
in
  print_thm th;
  print "\nPASS anvil_packet_handle_frame\n"
end;
