open stringTheory;
(* These are the archive's object-language identifiers. Fresh names for
   fixture data live above the driver's reserved range. *)
Definition symbolsW_def:
 symbolsW = [
  ("main",2);("call",5);("q",8);("hole",9);("if",15);("=",17);
  ("hd",19);("tl",20);("simple-error",23);("+",29);("drive",32);
  ("x",36);("edge",39);("yes",51);("no",52);("*",63);
  ("whistle-generalize",82);("lookup",116);("dispatch",121);("lit",166);
  ("program",1001);("tree",1002);("interp",1003);("add",1004);
  ("mul",1005);("const",1006);("arg",1007);("invalid",1008)]
End
Theorem symbols_distinct:
 ALL_DISTINCT (MAP (of_string o FST) symbolsW) ∧ ALL_DISTINCT (MAP SND symbolsW)
Proof EVAL_TAC
QED
Definition decodeW_def:
 (decodeW VNil = SOME Nil) ∧
 (decodeW (VCons a b) =
   OPTION_BIND (decodeW a) (λx. OPTION_MAP (Cell x) (decodeW b))) ∧
 (decodeW (VSym name) =
    if name ≠ [] ∧ LENGTH name ≤ 9 ∧ EVERY (λc. 48 ≤ c ∧ c ≤ 57) name then
       SOME (Num (&(FOLDL (λn c. 10*n+(c-48)) 0 name)))
    else OPTION_MAP Sym (ALOOKUP (MAP (λ(k,i). (of_string k,i)) symbolsW) name)) ∧
 (decodeW _ = NONE)
End
Definition readW_def:
 readW bytes = OPTION_BIND (formsN bytes) decodeW
End
Definition proofW_def:
 proofW bytes = case formsN bytes of
   SOME (VCons (VSym tag) tail) =>
      if tag = of_string "atlas-v3" then decodeW tail else NONE
   | _ => NONE
End
Definition parsedW_def:
 parsedW src core ir pr p s r d ⇔
   readW src = SOME (enc [p;s]) ∧ readW core = SOME p ∧
   readW ir = SOME (enc [rootKey s;r]) ∧ proofW pr = SOME (enc [rootKey s;d])
End
fun fileW path =
 let val input = BinIO.openIn path
 in stringSyntax.fromMLstring
      (Byte.bytesToString (BinIO.inputAll input before BinIO.closeIn input)) end;
fun filesW dir = map (fn f=>fileW (dir^"/"^f))
   ["input.atlas","program.core","program.ir","program.proof"];
val [asrc,acore,air,apr] = filesW "artifact";
val _ = save_thm ("affine_parse",prove(
 “parsedW ^asrc ^acore ^air ^apr affineCoreW affineStaticW affineRowsW affineProofW”,
 EVAL_TAC));
