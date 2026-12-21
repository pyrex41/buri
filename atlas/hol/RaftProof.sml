val raftSourceDef = coreFile "raftSource" "system.coreast";
val memberDef = decodeFile "fast_1" "fast_1.ast";
val raftInput = TextIO.openIn "raft.cases";
fun raftCase name =
  let val goal = Parse.Term [QUOTE (valOf (TextIO.inputLine raftInput))]
      val t = (PURE_REWRITE_CONV [raftSourceDef,memberDef] THENC EVAL) goal
  in save_thm(name,closed(EQT_ELIM t)) end;
val _ = app (fn s => ignore (raftCase s))
  ["plan_source","plan_residual","election_source","election_residual"];
val _ = TextIO.closeIn raftInput;
