open HolKernel Parse boolLib bossLib CertifiedTheory ExtraTheory;
val _ = new_theory "NamedRows";
fun emit (name,th) =
 let fun save (i,row) =
       if null(hyp row) andalso null(free_vars(concl row)) andalso
          (Tag.isDisk (Thm.tag row) orelse Tag.isEmpty (Thm.tag row))
       then ignore(save_thm(name^"_row_"^Int.toString i,row))
       else raise Fail "untrusted row"
 in List.app save (ListPair.zip(List.tabulate(length (CONJUNCTS th),fn i=>i),CONJUNCTS th)) end;
val _ = List.app (fn (name,th) =>
  if String.isSuffix "_heap_rows" name then emit(String.substring(name,0,size name-10),th) else ())
  (DB.thms "Certified" @ DB.thms "Extra");
val _ = export_theory();
