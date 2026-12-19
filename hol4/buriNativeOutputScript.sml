open HolKernel Parse boolLib bossLib arithmeticTheory listTheory buriNativeArithmeticTheory integerTheory;
val _ = new_theory "buriNativeOutput";

(* Input is alternating identifiers and HOL terms. Never load generated ML. *)
val stream = TextIO.openIn "NativeOutput.goals";
fun readGoals acc =
  case TextIO.inputLine stream of
    NONE => rev acc
  | SOME line =>
      let val id = String.substring(line,0,size line - 1)
          val text = valOf (TextIO.inputLine stream)
          val tm = Parse.Term [QUOTE text]
      in if type_of tm = bool andalso null (free_vars tm) andalso
            null (type_vars_in_term tm) andalso is_forall tm
         then readGoals ((id,tm)::acc)
         else raise Fail id
      end;
val goals = readGoals [];
val _ = TextIO.closeIn stream;
val _ = List.app (fn (id,_) =>
    print ("BURI_GOAL NativeOutput." ^ id ^ " UNKNOWN\n")) goals;
val _ = buriTerm.emit "NativeOutput." goals;
val _ = export_theory();
