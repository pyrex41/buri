(* The pinned ELF projection supplies data only. K T is synthetic. *)
local
  val stream = BinIO.openIn "run_primitive.bin"
  val raw = BinIO.inputN (stream,8191) before BinIO.closeIn stream
  fun byte i = wordsSyntax.mk_word
    (Arbnum.fromInt (Word8.toInt (Word8Vector.sub(raw,i))),Arbnum.fromInt 8)
  val data = listSyntax.mk_list (List.tabulate (8190,byte),“:word8”)
  val tm = “let m = λa. let i = w2n (a - 0x1da80w) in
               if i < 8190 then SOME (EL i ^data) else NONE in
            runStackCode021 m (K T) /\ runLimitCode021 m (K T)”
  val th = EVAL tm
in
  val _ = if Word8Vector.length raw = 8190 andalso null (hyp th) andalso
             aconv (lhs (concl th)) tm andalso aconv (rhs (concl th)) boolSyntax.T
          then () else raise Fail "invalid run_primitive stack projection";
end;
