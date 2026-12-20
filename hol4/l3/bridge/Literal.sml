(* A derived instance, with all premises retained, for the locked function.
   The ELF data is read as bytes. It cannot supply an inference. *)
local
  val stream = BinIO.openIn "run_primitive.bin"
  val raw = BinIO.inputN (stream,8191) before BinIO.closeIn stream
  val _ = if Word8Vector.length raw = 8190 then ()
          else raise Fail "wrong run_primitive size"
  fun byte i = wordsSyntax.mk_word
    (Arbnum.fromInt (Word8.toInt (Word8Vector.sub(raw,i))),Arbnum.fromInt 8)
  val literal = listSyntax.mk_list (List.tabulate (8190,byte),“:word8”)
  fun check name th =
    let val tm = #2 (valOf (List.find (fn (n,_) => n = name) goals))
        val (sub,rest) = dest_forall tm
        val (image,body) = dest_forall rest
        val expected = mk_forall (sub,subst [image |-> literal] body)
        val fresh = genvar (type_of sub)
        val instance = GEN fresh (SPECL [fresh,literal] th)
        val tag = Thm.tag instance
    in if null (hyp instance) andalso aconv (concl instance) expected andalso
          (Tag.isEmpty tag orelse Tag.isDisk tag)
       then print ("BURI_LOCKED_INSTANCE " ^ name ^ "\n")
       else raise Fail ("invalid literal specialization " ^ name)
    end
in
  val _ = check "overflow_run" overflow_run
  val _ = check "bridge_witness" bridge_witness
end;
