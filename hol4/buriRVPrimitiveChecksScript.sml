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
val _ = export_theory ();
