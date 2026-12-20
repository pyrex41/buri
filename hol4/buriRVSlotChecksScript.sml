open HolKernel Parse boolLib bossLib arithmeticTheory listTheory bitTheory buriRVSlotsTheory;
val _ = new_theory "buriRVSlotChecks";

(* Each EVAL result supplies only the ground input state to the next chunk.
   The run does not register a theorem about an arbitrary stream. *)
fun eval tm =
 let val th = EVAL tm in
   if null (hyp th) then rhs (concl th) else raise Fail "slot assumptions" end;
fun chunk acc line =
 let val ns = map (numSyntax.mk_numeral o Arbnum.fromString)
                  (String.tokens Char.isSpace line)
     val units = listSyntax.mk_list (ns,numSyntax.num)
 in (eval ``FOLDL read_unit ^acc ^units``,length ns) end;
val file = TextIO.openIn "slots.txt";
fun walk acc n =
 case TextIO.inputLine file of
   NONE => if n = 16435 andalso aconv acc ``Done`` then () else raise Fail "slot stream"
 | SOME line => let val (next,k) = chunk acc line in
                  if aconv next ``Bad`` then raise Fail ("slot chunk at "^Int.toString n)
                  else walk next (n+k) end;
fun probe (line,expected) =
 let val (v,_) = chunk ``Scan [2] 0 RangeStart`` line in
   if aconv v expected then () else (print_term v; raise Fail line) end;
val _ = List.app probe [
 ("0 1 0 0 0",``Done``),
 ("0 1 1073741823 1 0 0 0",``Done``),
 ("0 1 1073741823 1",``Scan [2] 1 (EscapeHigh 1 1)``),
 ("0 1 1073741823 287825 0 0 0",``Bad``),
 ("0 1 1 0 0",``Bad``),
 ("0 1 1073741824 0 0",``Bad``),
 ("1 2 0 0 0 0",``Bad``),
 ("0 1 0 0 1 0 0 0",``Bad``),
 ("0 0 0",``Bad``),("1 0",``Bad``)];
val _ = walk ``Scan [7046;12426;83] 0 RangeStart`` 0;
val _ = TextIO.closeIn file;
val _ = export_theory ();
