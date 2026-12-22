open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AtlasSourceTheory AtlasSourceParseTheory;
open AtlasAffineTheory AtlasTreeTheory;
val _ = new_theory "AtlasRows";

(* Pair each derivation key with exactly one declared function. *)
Definition rowPairs_def:
 (rowPairs VNil VNil = SOME []) ∧
 (rowPairs (VCons (VCons key (VCons ps (VCons body VNil))) rows)
           (VCons (VCons (VSym name) (VCons k (VCons calls VNil))) certs) =
    if key ≠ k then NONE else
    case (symbols ps,symbols calls,rowPairs rows certs) of
      (SOME args,SOME edges,SOME rest) =>
         SOME ((key,name,args,body,edges)::rest)
    | _ => NONE) ∧
 (rowPairs _ _ = NONE)
End

Definition resolveRow_def:
 (resolveRow key [] = NONE) ∧
 (resolveRow key ((k,name,ps,b,cs)::rs) =
   if key = k then SOME (name,LENGTH ps) else resolveRow key rs)
End

(* Each subtree yields its expression and its ordered references. *)
Definition rowExpr_def:
 (rowExpr 0 env ps v = NONE) ∧
 (rowExpr (SUC n) env ps v =
   case v of
    VSym s => (if MEM s ps then SOME (EVar s,[]) else NONE)
  | VNum k => SOME (ENum k,[])
  | VCons (VSym f) args =>
     (if f = t "q" then
        (case args of VCons a VNil => SOME (datum a,[]) | _ => NONE)
      else if f = t "edge" then
        (case args of VCons k (VCons xs (VCons reason VNil)) =>
           (case (resolveRow k env,parse_args (rowExpr n env ps) xs) of
             (SOME (name,arity),SOME es) =>
              if LENGTH es = arity then
                SOME (ECall name (MAP FST es),name::FLAT (MAP SND es))
              else NONE
           | _ => NONE)
         | _ => NONE)
      else case parse_args (rowExpr n env ps) args of
        NONE => NONE
      | SOME es =>
        if f = t "if" then
          (case MAP FST es of [a;b;c] => SOME (EIf a b c,FLAT (MAP SND es)) | _ => NONE)
        else if MEM f (MAP t ["+";"*";"=";"hd";"tl";"simple-error"]) ∧
             LENGTH es = (if MEM f (MAP t ["+";"*";"="]) then 2 else 1)
          then SOME (ECall f (MAP FST es),FLAT (MAP SND es))
          else NONE)
  | _ => NONE)
End

Definition decodeRows_def:
 (decodeRows env [] = SOME []) ∧
 (decodeRows env ((k,name,ps,b,edges)::rs) =
   case (rowExpr (parse_depth b) env ps b,decodeRows env rs) of
     (SOME (e,cs),SOME ds) =>
       if cs = edges ∧ ALL_DISTINCT ps then SOME ((name,ps,e)::ds) else NONE
   | _ => NONE)
End

Definition certifiedRows_def:
 certifiedRows ir cert =
  case (OPTION_MAP numbers (formsN ir),OPTION_MAP numbers (formsN cert)) of
   (SOME (VCons entry (VCons rows VNil)),
    SOME (VCons (VSym tag) (VCons (VSym name) (VCons cs VNil)))) =>
     (case rowPairs rows cs of NONE => NONE | SOME env =>
       if tag = t "atlas-v1" ∧ name = t "atlas.main" ∧
          ALL_DISTINCT (MAP FST env) ∧
          ALL_DISTINCT (MAP (λ(k,f,p,b,c). f) env) ∧
          resolveRow entry env = SOME (name,1)
       then decodeRows env env else NONE)
  | _ => NONE
End

Definition wireDefs_def:
 wireDefs bytes = OPTION_BIND (formsN ("(" ++ bytes ++ ")"))
                              (λrows. parseDefsN (numbers rows))
End

Definition validatesRows_def:
 validatesRows ir cert bytes ⇔
    IS_SOME (certifiedRows ir cert) ∧ certifiedRows ir cert = wireDefs bytes
End

Theorem validated_execution:
 ∀ir cert bytes. validatesRows ir cert bytes ⇒
  ∃ds. certifiedRows ir cert = SOME ds ∧ wireDefs bytes = SOME ds ∧
       ∀entry fuel world.
         OPTION_MAP (λrows. go fuel (installAll rows entry) world)
           (wireDefs bytes) =
         SOME (go fuel (installAll ds entry) world)
Proof
 simp [validatesRows_def] >> rpt gen_tac >>
 Cases_on ‘certifiedRows ir cert’ >> simp [] >> metis_tac []
QED

Definition entryMatches_def:
 entryMatches src ir ⇔
   case (formsN src,formsN ir) of
    (SOME (VCons ds (VCons data VNil)),SOME (VCons key rows)) =>
       key = VCons (VSym (t "main"))
          (VCons (VCons (VCons (VSym (t "q")) (VCons data VNil))
                        (VCons (VSym (t "hole")) VNil)) VNil)
   | _ => F
End

fun bytes path =
 let val f = BinIO.openIn path
 in stringSyntax.fromMLstring (Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)) end;
val src = bytes "tree.atlas";
val ir = bytes "tree.ir";
val cert = bytes "tree.cert";
val dst = bytes "tree.kl";
val rows = save_thm ("tree_rows",prove(
 “entryMatches ^src ^ir ∧ validatesRows ^ir ^cert ^dst”, EVAL_TAC));
val _ = save_thm ("tree_bundle",CONJ rows tree_equivalence);
val _ = export_theory();
