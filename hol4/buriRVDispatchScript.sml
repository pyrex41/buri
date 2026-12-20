open HolKernel Parse boolLib bossLib wordsTheory wordsLib listTheory
     buriRVEntryStepTheory buriRVArithmetic021Theory;
val _ = new_theory "buriRVDispatch";

Definition snapshot_def:
 snapshot (a:word64,b:word64,c:word64,d:word64,e:word64,f:word64,g:word64,h:word64) (i:num) =
   if i = 5 then a else if i = 6 then b else if i = 8 then c else
   if i = 10 then d else if i = 11 then e else if i = 12 then f else
   if i = 18 then g else if i = 28 then h else 0w
End

(* Infer a separate successful read witness from each load's destination.
   This checks alignment and register consistency, not memory contents. *)
Definition adjacent_def:
 adjacent (pc,ins,rs) (next:word64,unused:word32,post) <=>
   let read = (case rv_decode ins of
                 SOME (_,RVLoad d s off) => (\a. SOME (snapshot post d))
               | _ => (\a. NONE)) in
   case rv_step read ins pc (snapshot rs) of
     NONE => F
   | SOME (pc',regs) => pc' = next /\
       EVERY (\i. regs i = snapshot post i) [5;6;8;10;11;12;18;28]
End

val input = TextIO.openIn "rv64-entry.tsv";
val _ = case TextIO.inputLine input of
    SOME "pc\tbytes\tx5\tx6\tx8\tx10\tx11\tx12\tx18\tx28\n" => ()
  | _ => raise Fail "trace header";
fun word n s =
  if size s > 0 andalso size s <= n div 4 andalso CharVector.all Char.isHexDigit s
  then Parse.Term [QUOTE ("(0x" ^ s ^ "w:word" ^ Int.toString n ^ ")")]
  else raise Fail "trace word";
fun little s = if s = "" then "" else little (String.extract(s,2,NONE)) ^ String.substring(s,0,2);
fun row _ =
  case String.tokens Char.isSpace (valOf (TextIO.inputLine input)) of
    pc::bytes::regs =>
      if (size bytes = 4 orelse size bytes = 8) andalso length regs = 8
         andalso ((size bytes = 8) =
           String.isSubstring (String.str (String.sub(bytes,1))) "37bBfF")
      then pairSyntax.list_mk_pair [word 64 pc,word 32 (little bytes),
                                     pairSyntax.list_mk_pair (map (word 64) regs)]
      else raise Fail "trace shape"
  | _ => raise Fail "trace row";
fun check i n =
  let val rows = List.tabulate (n,row)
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
      val finish = “FST (SND ^last) = (0x8302w:word32)”
  in store_thm ("dispatch_" ^ Int.toString i,list_mk_conj (edges @ [finish]),
                EVAL_TAC) end;
val _ = ListPair.map (fn (i,n) => check i n) ([1,2,3,4,5],[19,22,9,18,18]);
val _ = if TextIO.endOfStream input then TextIO.closeIn input else raise Fail "extra rows";
val _ = export_theory();
