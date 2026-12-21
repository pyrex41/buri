open SurfaceTheory;
fun contents file =
 let val inp = TextIO.openIn file
     val bytes = TextIO.inputAll inp
     val _ = TextIO.closeIn inp
 in stringSyntax.fromMLstring bytes end;

(* Read original bytes separately. A successful theorem ties the abstract
   syntax and name tables to those bytes, including whitespace and sites. *)
fun checkBytes name pdef qdef i j =
 let val inp = TextIO.openIn (name^".names")
     fun symbols () = Parse.typedTerm [QUOTE(valOf(TextIO.inputLine inp))] “:names”
     val src = symbols ()
     val dst = symbols ()
     val vs = symbols ()
     val entry = stringSyntax.fromMLstring (hd(String.tokens Char.isSpace (valOf(TextIO.inputLine inp))))
     val _ = TextIO.closeIn inp
     fun exact kl table d idx symbol ext =
       let val file = contents(name^ext)
           val p = lhs(concl d)
           val goal = “canonical ^kl ^table ^vs ^p ^idx ^symbol ^file”
           val result = (PURE_REWRITE_CONV [d] THENC EVAL) goal
       in if aconv (rhs(concl result)) T then closed (EQT_ELIM result)
          else (print_term (rhs(concl result)); raise Fail ("canonical mismatch "^ext)) end
 in CONJ (exact F src pdef i (stringSyntax.fromMLstring "main") ".core")
         (exact T dst qdef j entry ".kl") end;
