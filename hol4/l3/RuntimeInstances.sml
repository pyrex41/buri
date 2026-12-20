(* Instantiate both image variables, leaving all execution premises intact.
   Only the separate existence theorem has a closed data premise. *)
local
  fun bytes file count =
    let val stream = BinIO.openIn file
        val raw = BinIO.inputN (stream,count+1) before BinIO.closeIn stream
        val _ = if Word8Vector.length raw = count then () else raise Fail file
        fun byte i = wordsSyntax.mk_word
          (Arbnum.fromInt (Word8.toInt (Word8Vector.sub(raw,i))),Arbnum.fromInt 8)
    in listSyntax.mk_list (List.tabulate (count,byte),“:word8”) end
  val code = bytes "run_primitive.bin" 8190
  val table = bytes "run-table.bin" 596
  fun validate name expected th =
    let val tag = Thm.tag th
    in if null (hyp th) andalso aconv (concl th) expected andalso
          (Tag.isEmpty tag orelse Tag.isDisk tag)
       then (print ("BURI_LOCKED_INSTANCE " ^ name ^ "\n"); th)
       else raise Fail ("invalid runtime specialization " ^ name)
    end
  fun specialize name th =
    let val tm = #2 (valOf (List.find (fn (n,_) => n = name) goals))
        val (sub,rest) = dest_forall tm
        val (image,rest') = dest_forall rest
        val (offsets,body) = dest_forall rest'
        val expected = mk_forall (sub,subst [image |-> code, offsets |-> table] body)
        val fresh = genvar (type_of sub)
    in validate name expected (GEN fresh (SPECL [fresh,code,table] th)) end
in
  fun check_runtime_bytes (label,file,count,constant) =
    let val expected = mk_eq(constant,bytes file count)
    in validate label expected (EQT_ELIM (EVAL expected)) end
  fun check_runtime_instances_with evaluate (entry,proof) (witness,existence) label =
  let val _ = specialize entry proof
      val instance = specialize witness existence
      val (vars,body) = strip_forall (concl instance)
      val (prem,exists) = dest_imp body
      val closed = GENL vars (MP (SPECL vars instance) (EQT_ELIM (evaluate prem)))
  in validate label (list_mk_forall (vars,exists)) closed end
end;
val check_runtime_instances = check_runtime_instances_with EVAL;
