(* The replay checks migration/rv64-entry.json's memory_sha256 before staging
   migration/rv64-memory.tsv. With header counted, rows 55-72 are add and
   74-91 are sub. Rows 73 and 92 are the return destination, not body code.
   Each image has 58 observed bytes. Offsets 6 through 9 stay absent. *)
local
  fun requireImage b = if b then () else raise Fail "rv64-memory.tsv: unexpected arithmetic image layout"
  val input = TextIO.openIn "rv64-memory.tsv"
  val raw = TextIO.inputN (input,2085) before TextIO.closeIn input
  val _ = requireImage (size raw = 2084)
  val lines = Vector.fromList (String.fields (fn c => c = #"\n") raw)
  val _ = requireImage (Vector.length lines = 93 andalso Vector.sub(lines,92) = "" andalso
                        Vector.sub(lines,0) = "pc\tbytes\taddress\tdata")
  fun digit c =
    if #"0" <= c andalso c <= #"9" then Char.ord c - 48
    else if #"a" <= c andalso c <= #"f" then Char.ord c - 87
    else raise Fail "rv64-memory.tsv: invalid hexadecimal"
  fun hex s = List.foldl (fn (c,v) => 16*v + digit c) 0 (String.explode s)
  fun recordAt i =
    case String.fields (fn c => c = #"\t") (Vector.sub(lines,i+1)) of
      [pc,bytes,addr,data] =>
        let val _ = requireImage (size pc = 5 orelse size pc = 6)
            val _ = requireImage (size bytes = 4 orelse size bytes = 8)
            val _ = requireImage ((addr = "-" andalso data = "-") orelse
              (size addr = 8 andalso size data = 16 andalso
               List.all (fn c => digit c < 16) (String.explode (addr ^ data))))
            val bs = List.tabulate (size bytes div 2,fn j => hex (String.substring(bytes,2*j,2)))
            val _ = requireImage ((hd bs mod 4 = 3) = (length bs = 4))
        in (hex pc,bs,addr,data) end
    | _ => raise Fail "rv64-memory.tsv: expected four fields"
  val rows = Vector.tabulate (91,recordAt)
  fun wordTerm bits v = wordsSyntax.mk_word (Arbnum.fromInt v,Arbnum.fromInt bits)
  fun image first base middle =
    let val offsets = [0,2,10,12,14,18,22,26,30,middle,36,40,44,48,52,54,56,60,62]
        fun emit j =
          let val (pc,bs,addr,data) = Vector.sub(rows,first-2+j)
              val off = List.nth(offsets,j)
              val stop = if j = 1 then 6 else List.nth(offsets,j+1)
              val _ = requireImage (pc = base + off andalso length bs = stop - off)
              val _ = requireImage ((addr,data) =
                (case j of 3 => ("5dd711a0","0800000000000000")
                         | 16 => ("5dd71188","58b6080000000000")
                         | _ => ("-","-")))
          in List.tabulate (length bs,fn k =>
               pairSyntax.mk_pair (wordTerm 64 (pc+k),wordTerm 8 (List.nth(bs,k)))) end
        val _ = requireImage (Vector.sub(lines,first+17) = "8b658\t130484fd\t-\t-")
        val pairs = List.concat (List.tabulate (18,emit))
        val _ = requireImage (length pairs = 58)
    in listSyntax.mk_list (pairs, ``:word64 # word8``) end
  val addImage = image 55 0x13d830 32
  val subImage = image 74 0x13df60 34
in
  val bytesAdd021_def = Define `bytesAdd021 = ^addImage`;
  val bytesSub021_def = Define `bytesSub021 = ^subImage`;
end;
