(* Check the continuation projections without assuming observed execution.
   Installed permissions remain a separate hypothesis. *)
local
  val stream = TextIO.openIn "rv64-slow.tsv"
  val raw = TextIO.inputN (stream,18221) before TextIO.closeIn stream
  val lines = Vector.fromList (String.fields (fn c => c = #"\n") raw)
  fun check b = if b then () else raise Fail "invalid continuation capture"
  val _ = check (size raw = 18220 andalso Vector.length lines = 40 andalso
                 Vector.sub(lines,0) = "entry\tstep\tpc\tx8\tx18\tframe\tcontinuation"
                 andalso Vector.sub(lines,39) = "")
  fun sample count predicate sub =
    let fun row i =
          case String.fields (fn c => c = #"\t") (Vector.sub(lines,(if sub then 20 else 1)+i)) of
            [entry,step,_,_,_,frame,bytes] =>
              (check (entry = (if sub then "13df60" else "13d830") andalso
                      step = Int.toString i andalso size frame = 64 andalso size bytes = 384);
               bytes)
          | _ => raise Fail "bad continuation row"
        val bytes = row 0
        val _ = List.app (fn i => check (row i = bytes)) (List.tabulate (19,fn i => i))
        fun byte i =
          let val digits = String.substring(bytes,i*2,2)
              val _ = check (List.all Char.isHexDigit (String.explode digits))
              val n = valOf (StringCvt.scanString (Int.scan StringCvt.HEX) digits)
          in wordsSyntax.mk_word (Arbnum.fromInt n,Arbnum.fromInt 8) end
        val data = listSyntax.mk_list (List.tabulate (count,byte),“:word8”)
        val opn = if sub then boolSyntax.T else boolSyntax.F
        val limit = numSyntax.term_of_int count
        val tm = “let m = λa. let i = w2n (a - (entry_pc021 ^opn + 62w)) in
                    if i < ^limit then SOME (EL i ^data) else NONE in
                  ^predicate ^opn m (K T)”
        val th = EVAL tm
    in check (null (hyp th) andalso aconv (lhs (concl th)) tm andalso aconv (rhs (concl th)) boolSyntax.T)
    end
in
  fun checkContinuation n predicate = List.app (sample n predicate) [false,true];
end;
