open HolKernel Parse boolLib bossLib listTheory buriRVPrimitiveTheory;
val _ = new_theory "buriRVPrimitiveChecks";

(* Numeric slices only. Extraction and the segment layout are external inputs. *)
fun num s = numSyntax.term_of_int (valOf (Int.fromString s));
fun bytes s = listSyntax.mk_list (map num (String.tokens (fn c => c = #",") s), numSyntax.num);
fun check expected tm =
  let val th = EVAL tm
  in if null (hyp th) andalso aconv (rhs (concl th)) expected then ()
     else raise Fail "unexpected primitive record verdict" end;
val input = TextIO.openIn "records.txt";
fun loop i =
 case TextIO.inputLine input of
   NONE => if i = 149 then () else raise Fail "wrong row count"
 | SOME line =>
   let val (offset,raw,addr,data,label,a) =
             case String.tokens Char.isSpace line of
               [o1,r,d,p,l,v] => (o1,r,d,p,l,v)
             | _ => raise Fail "invalid row"
       val slot = numSyntax.term_of_int i
       val off = num offset and record = bytes raw and ptr = num addr
       val payload = bytes data and name = bytes label and arity = num a
       val tm = ``primitive_record ^slot ^off ^record ^ptr ^payload ^name ^arity``
       val _ = check T tm
       val _ = if i <> 0 then () else List.app (check F)
         [``primitive_record 1 ^off ^record ^ptr ^payload ^name ^arity``,
          ``primitive_record 0 ^off (TL ^record) ^ptr ^payload ^name ^arity``,
          ``primitive_record 0 ^off ^record (SUC ^ptr) ^payload ^name ^arity``,
          ``primitive_record 0 ^off ^record ^ptr ^payload ^name (SUC ^arity)``,
          ``primitive_record 0 ^off ^record ^ptr (TL ^payload) ^name ^arity``]
   in loop (i+1) end;
val _ = loop 0;
val _ = TextIO.closeIn input;
val hdr = TextIO.openIn "header.txt";
fun line () = hd (String.tokens Char.isSpace (valOf (TextIO.inputLine hdr)));
val header = bytes (line ());
val hashes = listSyntax.mk_list
  (map (numSyntax.mk_numeral o Arbnum.fromString) (String.tokens (fn c => c = #",") (line ())),
   numSyntax.num);
val trailer = bytes (line ());
val build = bytes (line ());
val fileSize = num (line ());
val start = num (line ());
val _ = check T ``image_layout ^fileSize ^start ^build ^header ^trailer =
                    SOME (70560,1012032,65740)``;
val _ = List.app (check T)
 [``image_layout ^fileSize (SUC ^start) ^build ^header ^trailer = NONE``,
  ``image_layout ^fileSize ^start (REVERSE ^build) ^header ^trailer = NONE``,
  ``image_layout ^fileSize ^start ^build ^header (TAKE 15 ^trailer ++ [0]) = NONE``,
  ``symbol_stride 134217728 0 = 20 /\ symbol_stride 134217729 0 = 24 /\
    symbol_stride 0 134217729 = 24``,
  ``image_extents 160 0 0 0 0 0 1 0 = SOME (120,120,24)``,
  ``image_extents 156 0 0 0 0 0 1 0 = NONE``,
  ``image_extents 180 4 0 0 4 0 1 1 = SOME (140,140,24)``,
  ``image_extents 180 4 0 0 2 0 1 1 = NONE``,
  ``image_extents 180 4 0 0 4 0 1 2 = NONE``,
  ``image_extents 180 0 18446744073709551615 1 0 0 1 0 = NONE``];
val _ = TextIO.closeIn hdr;
val _ = check T ``image_prefix ^header ^hashes``;
val _ = List.app (check F)
  [``image_prefix ^header (REVERSE ^hashes)``,
   ``le_bytes (DROP 112 ^header) = image_checksum 0 (TAKE 148 ^hashes)``,
   ``le_bytes (DROP 112 ^header) = image_checksum 0 (TAKE 147 ^hashes ++ [LAST ^hashes])``,
   ``le_bytes (DROP 112 ^header) = image_checksum 0 ^hashes``];
val _ = export_theory ();
