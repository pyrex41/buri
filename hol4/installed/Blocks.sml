(* Ground projection of two full block snapshots onto the proved sparse
   premise. The execute predicate is supplied, never inferred by the probe. *)
local
  val stream = TextIO.openIn "rv64-blocks.tsv"
  val raw = TextIO.inputN (stream,5395) before TextIO.closeIn stream
  val lines = Vector.fromList (String.fields (fn c => c = #"\n") raw)
  fun check b = if b then () else raise Fail "invalid full block capture"
  val _ = check (size raw = 5394 andalso Vector.length lines = 40 andalso
                 Vector.sub(lines,0) = "entry\tstep\tpc\tbytes" andalso Vector.sub(lines,39) = "")
  fun word bits n = wordsSyntax.mk_word (Arbnum.fromInt n,Arbnum.fromInt bits)
  fun digit c =
    if #"0" <= c andalso c <= #"9" then Char.ord c - 48
    else if #"a" <= c andalso c <= #"f" then Char.ord c - 87
    else raise Fail "invalid block hex"
  fun hex s = List.foldl (fn (c,v) => 16*v + digit c) 0 (String.explode s)
  fun sample sub =
    let val base = if sub then 0x13df60 else 0x13d830
        val offsets = [0,2,10,12,14,18,22,26,30,if sub then 34 else 32,36,40,44,48,52,54,56,60]
        fun row i =
          case String.fields (fn c => c = #"\t") (Vector.sub(lines,(if sub then 20 else 1)+i)) of
            [entry,step,pc,bytes] =>
              (check (size entry = 6 andalso hex entry = base andalso step = Int.toString i
                andalso size pc <= 6 andalso hex pc =
                  (if i = 18 then 0x8b658 else base + List.nth(offsets,i))
                andalso size bytes = 124); bytes)
          | _ => raise Fail "bad block row"
        val bytes = row 0
        val _ = List.app (fn i => check (row i = bytes)) (List.tabulate (19,fn i => i))
        fun pair i = pairSyntax.mk_pair (word 64 (base+i),word 8 (hex (String.substring(bytes,i*2,2))))
        val block = listSyntax.mk_list (List.tabulate (62,pair),``:word64 # word8``)
        val opn = if sub then boolSyntax.T else boolSyntax.F
        val tm = ``fullBlock021 ^opn (ALOOKUP ^block) (λa. IS_SOME (ALOOKUP ^block a))``
        val th = EVAL tm
    in check (null (hyp th) andalso aconv (lhs (concl th)) tm andalso aconv (rhs (concl th)) boolSyntax.T);
       print ("BURI_INSTALLED_CONTROL " ^ (if sub then "block_sub" else "block_add") ^ "\n")
    end
in
  val _ = List.app sample [false,true];
end;
