open HolKernel Parse boolLib bossLib listTheory stringTheory MachineTheory PrintStageTheory BridgeTheory;
val _=computeLib.upd_compset intReduce.add_int_compset;
fun readLines file =
 let val inp=TextIO.openIn file
     fun loop acc = case TextIO.inputLine inp of NONE => rev acc | SOME s=>loop(s::acc)
 in loop [] before TextIO.closeIn inp end;
fun strlist xs=listSyntax.mk_list(map stringSyntax.fromMLstring xs,“:string”);
val wordList=strlist(map (fn s=>String.substring(s,0,size s - 1)) (readLines "vocab"));
val vocabulary=new_definition("atlasWords_def",mk_eq(mk_var("atlasWords",type_of wordList),wordList));
val words=lhs(concl vocabulary);
val _=computeLib.add_funs [vocabulary];
fun numeral n=numSyntax.term_of_int n;
fun checkText name path def =
 let val kl=readLines(path^".kl") and shen=readLines(path^".shen")
     fun symbol s=List.nth(String.tokens Char.isSpace s,1)
     val pref=symbol(List.last kl)
     val off=valOf(Int.fromString(String.extract(symbol(hd kl),size pref,NONE)))
     val root=numeral(length kl-1)
     val f=“namedK ^(stringSyntax.fromMLstring pref) ^(numeral off) ^root”
     val p=lhs(concl def)
     val _=print("PRINTING "^name^"\n")
     val eq=AP_TERM “texts ^words ^f” def
     val rendered=CONV_RULE (RAND_CONV EVAL) eq
     val expected=pairSyntax.mk_pair(strlist kl,strlist shen)
     val _=if aconv (rhs(concl rendered)) expected then () else raise Fail ("byte mismatch "^name)
     val _=save_thm(name^"_files",rendered)
 in print("EXACT "^name^" "^Int.toString(length kl)^" definitions\n") end;
