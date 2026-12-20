(* Empirical projection only. K T is synthetic executable permission.
   The rows do not establish execution of the stub or of its return. *)
local
  fun check b = if b then () else raise Fail "invalid primitive capture"
  val stream = TextIO.openIn "rv64-primitive.tsv"
  val raw = TextIO.inputN (stream,4292) before TextIO.closeIn stream
  val lines = Vector.fromList (String.fields (fn c => c = #"\n") raw)
  val _ = check (size raw = 4291 andalso Vector.length lines = 40 andalso
      Vector.sub(lines,0) = "entry\tstep\tpc\tx9\tprogram\tjit\tprimitive\tstub\treturn_bytes"
      andalso Vector.sub(lines,39) = "")
  val offsets = Vector.fromList [0,2,10,12,14,18,22,26,30,32,36,40,44,48,52,54,56,60]
  fun hex n s = size s = n andalso List.all Char.isHexDigit (String.explode s)
  fun parse s = valOf (StringCvt.scanString (Int.scan StringCvt.HEX) s)
  fun row i =
    let val sub = i >= 19
        val k = i mod 19
        val start = if sub then "13df60" else "13d830"
        val expected = if k = 18 then "8b658" else
          String.map Char.toLower (Int.fmt StringCvt.HEX
            (parse start + (if sub andalso k = 9 then 34 else Vector.sub(offsets,k))))
    in case String.fields (fn c => c = #"\t") (Vector.sub(lines,i+1)) of
       [entry,step,pc,x9,program,jit,primitive,stub,ret] =>
         (check (entry = start andalso step = Int.toString k andalso pc = expected
                 andalso List.all (hex 8) [x9,program,jit] andalso primitive = "66196"
                 andalso hex 44 stub andalso hex 16 ret);
          (primitive,stub,ret))
     | _ => raise Fail "bad primitive row"
    end
  val (pointer,bytes,continuation) = row 0
  val _ = List.app (fn i => check (row i = (pointer,bytes,continuation))) (List.tabulate (38,fn i => i))
  fun word n s = wordsSyntax.mk_word (Arbnum.fromInt (parse s),Arbnum.fromInt n)
  val base = word 64 pointer
  val data = listSyntax.mk_list
    (List.tabulate (22,fn i => word 8 (String.substring(bytes,2*i,2))),“:word8”)
in
  fun checkStubBytes predicate =
  let val tm = “let m = λa. let i = w2n (a - ^base) in
                if i < 22 then SOME (EL i ^data) else NONE in
              ^predicate m (K T)”
      val th = EVAL tm
  in check (null (hyp th) andalso aconv (lhs (concl th)) tm andalso
                 aconv (rhs (concl th)) boolSyntax.T)
  end;
  fun checkExitBytes predicate =
    let val site = listSyntax.mk_list
          (List.tabulate (8,fn i => word 8 (String.substring(continuation,2*i,2))),“:word8”)
        fun sample opn =
          let val tm = “let m = λa. let i = w2n (a - (entry_pc021 ^opn + 254w)) in
                            if i < 8 then SOME (EL i ^site)
                            else ALOOKUP (if ^opn then bytesSub021 else bytesAdd021) a in
                          ^predicate ^opn m (K T)”
              val th = EVAL tm
          in check (null (hyp th) andalso aconv (lhs (concl th)) tm andalso
                    aconv (rhs (concl th)) boolSyntax.T)
          end
    in List.app sample [boolSyntax.F,boolSyntax.T] end;
end;
