open HolKernel Parse boolLib bossLib wordsTheory wordsLib listTheory alistTheory
     buriRVEntryStepTheory buriRVArithmetic021Theory;
val _ = new_theory "buriRVDispatch";

Definition snapshot_def:
 snapshot (a:word64,b:word64,c:word64,d:word64,e:word64,f:word64,g:word64,h:word64) (i:num) =
   if i = 5 then a else if i = 6 then b else if i = 8 then c else
   if i = 10 then d else if i = 11 then e else if i = 12 then f else
   if i = 18 then g else if i = 28 then h else 0w
End

(* Fixed witnesses reconstructed from dispatch observations. No assertion
   that the real memory was immutable, mapped or readable. *)
Definition read_trace_def:
 read_trace (a:word64) : word64 option =
   ALOOKUP [(0x5dd71178w,0xa5e67db5w);(0xa5e67db0w,0x37w);
     (0xa5e67dc0w,0xa5e67dc9w);(0xa5e67dd8w,2w);(0x5dd71168w,0x13a73cw);
     (0x5dd71190w,0xa5e67e3dw);(0xa5e67e38w,0x37w);
     (0xa5e67e48w,0xa5e67e51w);(0xa5e67e60w,1w);(0x5dd71180w,0x13a874w);
     (0x5dd711a8w,0w);(0x5dd71198w,0x13a964w);
     (0x5dd711a0w,8w);(0x5dd71188w,0x8b658w)] a
End

Definition half_trace_def:
 half_trace (a:word64) : word16 option =
   ALOOKUP [(0x13b110w,0x4305w);(0x13b112w,0x463w);(0x13b114w,0x66w);
     (0x13b11aw,0x6808w);(0x13b11cw,0x593w);(0x13b11ew,0xffb5w);
     (0x13b120w,0xf293w);(0x13b122w,0x75w);(0x13b124w,0x9e63w);
     (0x13b126w,0x202w);(0x13b128w,0x3583w);(0x13b12aw,0xffb5w);
     (0x13b12cw,0x313w);(0x13b12ew,0x23f0w);(0x13b130w,0x8363w);
     (0x13b132w,0x265w);(0x13b134w,0xf593w);(0x13b136w,0xff5w);
     (0x13b138w,0x313w);(0x13b13aw,0x370w);(0x13b13cw,0x9263w);
     (0x13b13ew,0x265w);(0x13b140w,0x3583w);(0x13b142w,0xb5w);
     (0x13b144w,0xb583w);(0x13b146w,0xf5w);(0x13b148w,0x4309w);
     (0x13b14aw,0x8663w);(0x13b14cw,0x65w);(0x13b14ew,0x9181w);
     (0x13b150w,0x4309w);(0x13b152w,0x9763w);(0x13b154w,0x65w);
     (0x13b156w,0x513w);(0x13b158w,0xa40w);(0x13b15aw,0x3303w);
     (0x13b15cw,0x4w);(0x13b15ew,0x8302w);(0x13b160w,0x513w);
     (0x13b162w,0x1240w);(0x13b164w,0x3303w);(0x13b166w,0x4w);
     (0x13b168w,0x8302w);(0x13d830w,0x4309w);(0x13d832w,0x463w);
     (0x13d834w,0x66w);(0x13d83aw,0x854aw);(0x13d83cw,0x6c0cw);
     (0x13d83ew,0x6633w);(0x13d840w,0xb5w);(0x13d842w,0x7293w);
     (0x13d844w,0x36w);(0x13d846w,0x9463w);(0x13d848w,0x202w);
     (0x13d84aw,0x42b3w);(0x13d84cw,0xb5w);(0x13d84ew,0x952ew);
     (0x13d850w,0x3e33w);(0x13d852w,0xb5w);(0x13d854w,0x4333w);
     (0x13d856w,0x55w);(0x13d858w,0x5313w);(0x13d85aw,0x3f3w);
     (0x13d85cw,0x4e33w);(0x13d85ew,0x1c3w);(0x13d860w,0x1763w);
     (0x13d862w,0xew);(0x13d864w,0x892aw);(0x13d866w,0x854aw);
     (0x13d868w,0x3303w);(0x13d86aw,0x4w);(0x13d86cw,0x8302w);
     (0x13df60w,0x4309w);(0x13df62w,0x463w);(0x13df64w,0x66w);
     (0x13df6aw,0x854aw);(0x13df6cw,0x6c0cw);(0x13df6ew,0x6633w);
     (0x13df70w,0xb5w);(0x13df72w,0x7293w);(0x13df74w,0x36w);
     (0x13df76w,0x9463w);(0x13df78w,0x202w);(0x13df7aw,0x42b3w);
     (0x13df7cw,0xb5w);(0x13df7ew,0x3e33w);(0x13df80w,0xb5w);
     (0x13df82w,0x8d0dw);(0x13df84w,0x4333w);(0x13df86w,0x55w);
     (0x13df88w,0x5313w);(0x13df8aw,0x3f3w);(0x13df8cw,0x4e33w);
     (0x13df8ew,0x1c3w);(0x13df90w,0x1763w);(0x13df92w,0xew);
     (0x13df94w,0x892aw);(0x13df96w,0x854aw);(0x13df98w,0x3303w);
     (0x13df9aw,0x4w);(0x13df9cw,0x8302w)] a
End

Definition fetch_trace_def:
 fetch_trace pc : word32 option =
   if word_bit 0 pc then NONE else
   case half_trace pc of NONE => NONE
   | SOME lo => if lo && 3w <> 3w then SOME (w2w lo)
     else case half_trace (pc + 2w) of NONE => NONE
          | SOME hi => SOME ((w2w hi << 16) || w2w lo)
End

Definition adjacent_def:
 adjacent (pc,ins,rs) (next:word64,unused:word32,post) <=>
   fetch_trace pc = SOME ins /\
   case rv_step read_trace ins pc (snapshot rs) of
     NONE => F
   | SOME (pc',regs) => pc' = next /\
       EVERY (\i. regs i = snapshot post i) [5;6;8;10;11;12;18;28]
End

Definition exit_trace_def:
 exit_trace (pc,ins,rs) target <=>
   fetch_trace pc = SOME ins /\ ins = 0x8302w /\
   case rv_step read_trace ins pc (snapshot rs) of
     NONE => F
   | SOME (pc',regs) => pc' = target /\
       EVERY (\i. regs i = snapshot rs i) [5;6;8;10;11;12;18;28]
End

Theorem trace_read_controls:
 fetch_trace 0x13b111w = NONE /\ fetch_trace 0x13b116w = NONE /\
 fetch_trace 0x13b112w = SOME 0x00660463w /\
 read_trace 0x5dd711a0w = SOME 8w /\ read_trace 0x5dd711a1w = NONE /\
 ~adjacent (0x13d83cw,0x6c0cw,(7w,2w,0x5dd71188w,28w,0w,2w,28w,58w))
           (0x13d83ew,0x00b56633w,(7w,2w,0x5dd71188w,28w,12w,2w,28w,58w)) /\
 ~exit_trace (0x13d86cw,0x8302w,(20w,0x8b658w,0x5dd71188w,36w,8w,28w,36w,0w))
             0x8b65aw
Proof
 EVAL_TAC
QED

fun openRows path = let val input = TextIO.openIn path
val _ = case TextIO.inputLine input of
    SOME "pc\tbytes\tx5\tx6\tx8\tx10\tx11\tx12\tx18\tx28\n" => ()
  | _ => raise Fail "trace header";
in input end;
val input = openRows "rv64-entry.tsv";
val exits = openRows "rv64-exits.tsv";
fun word n s =
  if size s > 0 andalso size s <= n div 4 andalso CharVector.all Char.isHexDigit s
  then Parse.Term [QUOTE ("(0x" ^ s ^ "w:word" ^ Int.toString n ^ ")")]
  else raise Fail "trace word";
fun little s = if s = "" then "" else little (String.extract(s,2,NONE)) ^ String.substring(s,0,2);
fun row input _ =
  case String.tokens Char.isSpace (valOf (TextIO.inputLine input)) of
    pc::bytes::regs =>
      if (size bytes = 4 orelse size bytes = 8) andalso length regs = 8
         andalso ((size bytes = 8) =
           String.isSubstring (String.str (String.sub(bytes,1))) "37bBfF")
      then pairSyntax.list_mk_pair [word 64 pc,word 32 (little bytes),
                                     pairSyntax.list_mk_pair (map (word 64) regs)]
      else raise Fail "trace shape"
  | _ => raise Fail "trace row";
(* Only the five final destination instructions lack an outgoing step. *)
Definition sampled_memory_def:
 sampled_memory (pc,ins,rs) (addr:word64,code:word32,datum) <=>
   pc = addr /\ ins = code /\
   case rv_decode ins of
     NONE => F
   | SOME (_,RVLoad rd base off) =>
       (case datum of NONE => F
        | SOME (a,v) => a = snapshot rs base + off /\ read_trace a = SOME v)
   | SOME _ => datum = NONE
End

val memInput = TextIO.openIn "rv64-memory.tsv";
val _ = case TextIO.inputLine memInput of
    SOME "pc\tbytes\taddress\tdata\n" => ()
  | _ => raise Fail "memory header";
fun sample snapshotRow =
  case String.tokens Char.isSpace (valOf (TextIO.inputLine memInput)) of
    [pc,bytes,a,v] =>
      let val addr = word 64 pc
          val _ = if (size bytes = 4 orelse size bytes = 8) andalso
                         ((size bytes = 8) =
                           String.isSubstring (String.str (String.sub(bytes,1))) "37bBfF")
                      then ()
                  else raise Fail "sample instruction size"
          val ins = word 32 (little bytes)
          val datum = if a = "-" andalso v = "-" then “NONE : (word64 # word64) option”
                      else if size v = 16 then
                        let val x = word 64 a and y = word 64 (little v)
                        in “SOME (^x,^y)” end
                      else raise Fail "sample read size"
      in “sampled_memory ^snapshotRow (^addr,^ins,^datum)” end
  | _ => raise Fail "memory row";
fun check i n =
  let val rows = List.tabulate (n,row input)
      (* Compare the arithmetic contract's entire ten-instruction
         input with the captured words and relative PCs. *)
      fun segment sub base =
        let fun relative row =
              let val (pc,rest) = pairSyntax.dest_pair row
                  val ins = fst (pairSyntax.dest_pair rest)
              in “(^pc - ^base,^ins)” end
            val pairs = map relative (List.take (List.drop(rows,4),10))
            val observed = listSyntax.mk_list (pairs,type_of (hd pairs))
        in store_thm ("arith_segment_" ^ Int.toString i,
                      “arith021 ^sub = ^observed”, EVAL_TAC) end
      val _ = case i of
                4 => ignore (segment “F” “0x13d83ew:word64”)
              | 5 => ignore (segment “T” “0x13df6ew:word64”)
              | _ => ()
      val edges = ListPair.map (fn (a,b) => “adjacent ^a ^b”)
                     (List.take(rows,n-1),tl rows)
      val last = List.last rows
      val target = word 64 (List.nth (["13a73c","13a874","13a964","8b658","8b658"],i-1))
      val observedExit = row exits i
      val samples = map sample (rows @ [observedExit])
      val _ = store_thm ("guest_memory_" ^ Int.toString i,
                         list_mk_conj samples, EVAL_TAC)
      val finish = “exit_trace ^last ^target”
  in store_thm ("dispatch_" ^ Int.toString i,list_mk_conj (edges @ [finish, “adjacent ^last ^observedExit”]),
                EVAL_TAC) end;
val _ = ListPair.map (fn (i,n) => check i n) ([1,2,3,4,5],[19,22,9,18,18]);
val _ = if TextIO.endOfStream input then TextIO.closeIn input else raise Fail "extra rows";
val _ = if TextIO.endOfStream exits then TextIO.closeIn exits else raise Fail "extra exits";
val _ = if TextIO.endOfStream memInput then TextIO.closeIn memInput else raise Fail "extra samples";
val _ = export_theory();
