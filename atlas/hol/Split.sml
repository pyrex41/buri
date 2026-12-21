open CoreReadTheory;
fun datumIn f=Parse.typedTerm [QUOTE(hd(lines f))] “:datum”;
val src=datumIn "split.datum";
val orig=coreFile "original" "split.orig";
val _=save_thm("original_encoding",prove(“rawCode original = ^src ∧ entries original ∧ table ^src = original”,REWRITE_TAC [orig] >> EVAL_TAC));
fun verifyRun name args =
 let val r=invoke (#2(hd paths)) args
     val _=if aconv(valof r)(raw name) then () else raise Fail "online output mismatch"
 in save_thm(name^"_value",r) end;
val _=verifyRun "split" [src,“Num 7”];
val _=verifyRun "splitCompiler" [static generator_accepted,src];
val shared=datumIn "shared.datum";
val _=verifyRun "shared" [shared,“Num 7”];
val _=verifyRun "sharedCompiler" [static generator_accepted,shared];
fun checkFile name =
 (decodeFile name (name^".ast");resolve name (DB.fetch "Split" (name^"_IR_def")));
val _=app checkFile ["split","splitCompiler","shared","sharedCompiler"];
Theorem split_observations:
 FST (goK original 2 [Num 7;Num 0] 12 initial) = OK (Sym 1) ∧
 FST (goK split_KL 2 [Num 0] 12 initial) = OK (Sym 0)
Proof REWRITE_TAC [orig,DB.fetch "Split" "split_KL_def"] >> EVAL_TAC
QED
val _=export_theory();
