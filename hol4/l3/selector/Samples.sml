(* The pinned ELF projection supplies data only. K T is synthetic. *)
local
  val stream = BinIO.openIn "sj_primitive.bin"
  val raw = BinIO.inputN (stream,63) before BinIO.closeIn stream
  fun byte i = wordsSyntax.mk_word
    (Arbnum.fromInt (Word8.toInt (Word8Vector.sub(raw,i))),Arbnum.fromInt 8)
  val data = listSyntax.mk_list (List.tabulate (62,byte),“:word8”)
  val tm = “let m = λa. let i = w2n (a - 0x1da40w) in
               if i < 62 then SOME (EL i ^data) else NONE in
            selectorCode021 m (K T)”
  val th = EVAL tm
in
  val _ = if Word8Vector.length raw = 62 andalso null (hyp th) andalso
             aconv (lhs (concl th)) tm andalso aconv (rhs (concl th)) boolSyntax.T
          then () else raise Fail "invalid sj_primitive selector projection";
end;

(* Read only the 32-bit little-endian field used by C.LW at record + 8.
   The remaining bytes are digest-bound but are not interpreted here. *)
local
  val stream = BinIO.openIn "primitive-table.bin"
  val raw = BinIO.inputN (stream,2385) before BinIO.closeIn stream
  fun field i =
    let fun byte j = Word8.toInt (Word8Vector.sub (raw,16*i+8+j))
        val n = List.foldr (fn (j,a) => byte j + 256*a) 0 [0,1,2,3]
    in wordsSyntax.mk_word (Arbnum.fromInt n,Arbnum.fromInt 32) end
  val arities = listSyntax.mk_list (List.tabulate (149,field),“:word32”)
  val tm = “selectorArities021 = ^arities”
  val th = EVAL tm
in
  val _ = if Word8Vector.length raw = 2384 andalso null (hyp th) andalso
             aconv (lhs (concl th)) tm andalso aconv (rhs (concl th)) boolSyntax.T
          then () else raise Fail "invalid ELF arity projection";
end;
