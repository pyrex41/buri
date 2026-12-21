open HolKernel Parse boolLib bossLib listTheory integerTheory SpecializeTheory MachineTheory;
val _ = computeLib.upd_compset intReduce.add_int_compset;
fun closed th =
  if null(hyp th) andalso null(free_vars(concl th)) andalso
     (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) then th
  else raise Fail "dependency check";
fun defineClosed name tm =
  if null(free_vars tm) then new_definition(name^"_def",mk_eq(mk_var(name,type_of tm),tm))
  else raise Fail "open AST";
fun readRow s = Parse.Term [QUOTE ("("^s^" : num # num list # expr)")];
exception DecodeMismatch;
fun decodeFile name path =
 let val inp = TextIO.openIn path
     fun rows xs ys =
       case TextIO.inputLine inp of
         NONE => (rev xs,rev ys)
       | SOME x => rows (readRow x::xs) (readRow (valOf(TextIO.inputLine inp))::ys)
     val (ir,kl) = rows [] []
     val _ = TextIO.closeIn inp
     fun program rs = listSyntax.mk_list(rs,“:num # num list # expr”)
     val source = defineClosed (name^"_IR") (program ir)
     val target = defineClosed (name^"_KL") (program kl)
     val dc = AP_TERM “decodeK” source
     val result = CONV_RULE (RAND_CONV EVAL) dc
     val _ = if aconv (rhs(concl result)) (rhs(concl target)) then () else raise DecodeMismatch
     val th = closed (TRANS result (SYM target))
     val _ = save_thm(name^"_decoded",th)
 in print ("DECODED "^name^" "^Int.toString(length kl)^" definitions\n"); target end;
fun coreFile name path =
  let val inp = TextIO.openIn path
      val s = TextIO.inputAll inp
      val _ = TextIO.closeIn inp
  in defineClosed name (Parse.Term [QUOTE ("("^s^" : functions)")]) end;
