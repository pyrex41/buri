open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AtlasSourceTheory AtlasSourceParseTheory;
open AtlasAffineTheory;
val _ = new_theory "AtlasTree";

(* Literal data never consults lexical scope. *)
Definition datum_def:
 (datum (VCons a d) = call "cons" [datum a;datum d]) ∧
 (datum (VSym s) = ESym s) ∧
 (datum (VNum n) = ENum n) ∧
 (datum (VBool b) = EBool b) ∧
 (datum _ = ENil)
End

(* First-order expression fragment. Only parameters are variables. *)
Definition treeRead_def:
 (treeRead 0 env ps v = NONE) ∧
 (treeRead (SUC n) env ps v =
  case v of
   VSym s => (if MEM s ps then SOME (EVar s) else NONE)
 | VNum k => SOME (ENum k)
 | VCons (VSym f) args =>
    (if f = t "q" then
       (case args of VCons a VNil => SOME (datum a) | _ => NONE)
     else if f = t "call" then
       (case args of VCons (VSym name) xs =>
          (case parse_args (treeRead n env ps) xs of
             SOME es => if MEM (name,LENGTH es) env then SOME (ECall name es) else NONE
           | _ => NONE)
        | _ => NONE)
     else if f = t "if" then
       (case parse_args (treeRead n env ps) args of
          SOME [a;b;c] => SOME (EIf a b c) | _ => NONE)
     else if MEM f (MAP t ["hd";"tl";"=";"+";"*";"simple-error"]) then
       (case parse_args (treeRead n env ps) args of
          SOME es => if LENGTH es = (if MEM f (MAP t ["+";"*";"="]) then 2 else 1)
                     then SOME (ECall f es) else NONE
        | _ => NONE)
     else NONE)
 | _ => NONE)
End

(* Collect signatures before reading bodies so forward and recursive
   references are checked against the same table. *)
Definition declared_def:
 (declared VNil = SOME []) ∧
 (declared (VCons row ds) =
    case row of VCons (VSym f) (VCons params (VCons body VNil)) =>
      (case (symbols params,declared ds) of
         (SOME ps,SOME rest) =>
           if MEM f (MAP FST prim_table) then NONE
           else SOME ((f,LENGTH ps)::rest)
       | _ => NONE)
    | _ => NONE) ∧
 (declared _ = NONE)
End
Definition readDefs_def:
 (readDefs env VNil = SOME []) ∧
 (readDefs env (VCons (VCons (VSym f) (VCons params (VCons body VNil))) ds) =
    case (symbols params,readDefs env ds) of
      (SOME ps,SOME defs) =>
       (if ALL_DISTINCT ps then
          OPTION_MAP (λe. (f,ps,e)::defs) (treeRead (parse_depth body) env ps body)
        else NONE)
     | _ => NONE) ∧
 (readDefs env _ = NONE)
End

Definition treeDefs_def:
 treeDefs ds = OPTION_BIND (declared ds) (λenv.
   if ALL_DISTINCT (MAP FST env) ∧ MEM (t "main",2) env then readDefs env ds else NONE)
End

Definition installAll_def:
 (installAll [] e = e) ∧
 (installAll ((f,ps,b)::ds) e =
   ELet (t "installed") (EDefun f ps b) (installAll ds e))
End

Definition executeDefs_def:
 executeDefs ds entry =
   if ALL_DISTINCT (MAP FST ds) then SOME (go 600 (installAll ds entry) w0)
   else NONE
End

(* Signature inventories are per-artifact obligations. The original list
   order is retained for execution. *)
Definition signatures_def:
 signatures expected defs =
   (LENGTH defs = LENGTH expected ∧
    EVERY (λ(f,ps,b). MEM (f,LENGTH ps) expected ∧ ALL_DISTINCT ps) defs)
End

Definition treeSource_def:
 treeSource bytes x =
   case OPTION_MAP numbers (formsN bytes) of
     SOME (VCons ds (VCons data VNil)) =>
       OPTION_BIND (treeDefs ds) (λdefs.
         if signatures [(t "main",2);(t "interp",2)] defs then
           executeDefs defs (call "main" [datum data;example_int x]) else NONE)
   | _ => NONE
End

Definition treeTarget_def:
 treeTarget bytes x =
   OPTION_BIND (formsN ("(" ++ bytes ++ ")")) (λrows.
     OPTION_BIND (parseDefsN (numbers rows)) (λdefs.
       if signatures [(t "atlas.main1",2);(t "atlas.main2",1);(t "atlas.main3",1);
                      (t "atlas.main4",1);(t "atlas.main",1)] defs then
         executeDefs defs (call "atlas.main" [example_int x]) else NONE))
End

fun bytes path =
 let val f = BinIO.openIn path
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val src = bytes "tree.atlas";
val dst = bytes "tree.kl";
val spec = save_thm ("tree_spec",prove(
 “∀x. treeSource ^src x = SOME (VDone [] (Normal (VNum (NInt (3*x + 2)))))”,
 gen_tac >> EVAL_TAC));
val impl = save_thm ("tree_impl",prove(
 “∀x. treeTarget ^dst x = SOME (VDone [] (Normal (VNum (NInt (3*x + 2)))))”,
 gen_tac >> EVAL_TAC));
val _ = save_thm ("tree_equivalence",prove(
 “∀x. treeTarget ^dst x = treeSource ^src x”,simp [spec,impl]));
val _ = export_theory();
