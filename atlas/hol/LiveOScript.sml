open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory RawTheory NamesMTheory ExecOTheory;
val _=new_theory "LiveO";
Theorem siteStepO:
 nextM siteO xs i = if MEM (siteO i) xs then nextM siteO xs (SUC i) else i
Proof irule stepM >> simp [distinctO]
QED
val _=computeLib.del_funs [nextM_def];
val _=computeLib.add_funs [siteStepO];
val _=computeLib.upd_compset intReduce.add_int_compset;
Theorem public0O:
 publicO [(2,[113;36],(enc [(Sym 903);(Sym 57);(Sym 113);(enc [(Sym 42);(Sym 113);(enc [(Sym 7);(Sym 57);(Sym 113)])])]))] = SOME (enc [(enc [(Sym 2);(enc [(Sym 113);(Sym 36)]);(enc [(Sym 126);(enc [(Sym 5);(Sym 2000)]);(Sym 113)])]);(enc [(Sym 2000);(enc []);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 57);(enc [(Sym 167);(Sym 902);(Sym 113);(enc [(Sym 7);(Sym 57);(Sym 113)])])])])])])])])])])])])])])])])])])])])])
Proof EVAL_TAC
QED
Theorem public1O:
 publicO [(2,[113;36],(enc [(Sym 904);(enc [(Sym 905);(Sym 36)]);(enc [(Sym 906);(Sym 36)]);(enc [(Sym 907);(Sym 36)]);(enc [(Sym 908);(Sym 36)]);(enc [(Sym 8);(enc [(Sym 42);(Sym 57);(Sym 113)])])]))] = SOME (enc [(enc [(Sym 2);(enc [(Sym 113);(Sym 36)]);(enc [(Sym 7);(enc [(Sym 19);(enc [(Sym 20);(Sym 36)])]);(enc [(Sym 7);(enc [(Sym 19);(enc [(Sym 20);(enc [(Sym 20);(Sym 36)])])]);(enc [(Sym 7);(enc [(Sym 19);(enc [(Sym 20);(enc [(Sym 20);(enc [(Sym 20);(Sym 36)])])])]);(enc [(Sym 7);(enc [(Sym 19);(enc [(Sym 20);(enc [(Sym 20);(enc [(Sym 20);(enc [(Sym 20);(Sym 36)])])])])]);(enc [(Sym 7);(enc [(Sym 8);(enc [(Sym 42);(Sym 57);(Sym 113)])]);(enc [(Sym 8);(enc [])])])])])])])])])
Proof EVAL_TAC
QED
Theorem public2O:
 publicO [(2,[113;36],(enc [(Sym 42);(Sym 57);(Sym 113)]))] = SOME (enc [(enc [(Sym 2);(enc [(Sym 113);(Sym 36)]);(enc [(Sym 167);(Sym 902);(Sym 57);(Sym 113)])])])
Proof EVAL_TAC
QED
Theorem public3O:
 publicO [(2,[113;36],(enc [(Sym 167);(Sym 901);(Sym 57);(Sym 113)]))] = NONE
Proof EVAL_TAC
QED
Theorem public4O:
 publicO [(2,[113;36],(enc [(Sym 42);(Sym 36);(enc [(Sym 42);(Sym 36);(Sym 36)])]));(2000,[],(enc [(Sym 8);(Num 0)]))] = SOME (enc [(enc [(Sym 2);(enc [(Sym 113);(Sym 36)]);(enc [(Sym 5);(Sym 2003)])]);(enc [(Sym 2000);(enc []);(enc [(Sym 8);(Num 0)])]);(enc [(Sym 2006);(enc []);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 36);(Sym 36)])])])])])])])])])])])])])])])])])]);(enc [(Sym 2003);(enc []);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 134);(enc [(Sym 8);(Num 0)]);(enc [(Sym 167);(Sym 901);(Sym 36);(enc [(Sym 5);(Sym 2006)])])])])])])])])])])])])])])])])])])])])
Proof EVAL_TAC
QED
Theorem public5O:
 publicO [(2,[113;36],(enc [(Sym 5);(Sym 469);(Sym 113)]));(469,[57],(enc [(Sym 42);(Sym 470);(enc [(Sym 134);(enc [(Sym 43);(Sym 470)]);(enc [(Sym 29);(Sym 57);(Sym 470)])])]))] = SOME (enc [(enc [(Sym 2);(enc [(Sym 113);(Sym 36)]);(enc [(Sym 5);(Sym 469);(Sym 113)])]);(enc [(Sym 469);(enc [(Sym 57)]);(enc [(Sym 167);(Sym 902);(Sym 470);(enc [(Sym 134);(enc [(Sym 43);(Sym 470)]);(enc [(Sym 29);(Sym 57);(Sym 470)])])])])])
Proof EVAL_TAC
QED
Theorem public6O:
 publicO [(2,[113;36],(enc [(Sym 5);(Sym 471);(Sym 113);(Sym 36)]));(471,[57;905],(enc [(Sym 15);(Sym 905);(enc [(Sym 5);(Sym 471);(Sym 57);(enc [(Sym 8);(Sym 0)])]);(Sym 57)]))] = SOME (enc [(enc [(Sym 2);(enc [(Sym 113);(Sym 36)]);(enc [(Sym 5);(Sym 471);(Sym 113);(Sym 36)])]);(enc [(Sym 471);(enc [(Sym 57);(Sym 905)]);(enc [(Sym 15);(Sym 905);(enc [(Sym 5);(Sym 471);(Sym 57);(enc [(Sym 8);(Sym 0)])]);(Sym 57)])])])
Proof EVAL_TAC
QED
Theorem public7O:
 publicO [(2,[113;36],(enc [(Sym 5);(Sym 472);(Sym 36)]))] = NONE
Proof EVAL_TAC
QED
Theorem public8O:
 publicO [(2,[113;36],(enc [(Sym 5);(Sym 2);(Sym 113)]))] = NONE
Proof EVAL_TAC
QED
Theorem public9O:
 publicO [(2,[36;36],(Sym 36))] = NONE
Proof EVAL_TAC
QED
Theorem public10O:
 publicO [(2,[113;36],(enc [(Sym 42);(Sym 57);(Sym 473)]))] = NONE
Proof EVAL_TAC
QED
Theorem public11O:
 publicO [(2,[113;36],(Sym 36));(2,[57;905],(Sym 57))] = NONE
Proof EVAL_TAC
QED
Theorem public12O:
 publicO [(2,[113],(Sym 113))] = NONE
Proof EVAL_TAC
QED
Theorem public13O:
 publicO [(2,[113;36],(enc [(Sym 8);(enc [(Sym 903);(Sym 113);(Sym 36);(Sym 474)])]))] = SOME (enc [(enc [(Sym 2);(enc [(Sym 113);(Sym 36)]);(enc [(Sym 8);(enc [(Sym 903);(Sym 113);(Sym 36);(Sym 474)])])])])
Proof EVAL_TAC
QED
val _=export_theory();
