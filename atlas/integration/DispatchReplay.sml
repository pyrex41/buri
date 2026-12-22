(* Shape materialization needs the view-aware driver. Check every
   ancestor as well as every current key before running the selector. *)
Definition flatPatterns_def:
 (flatPatterns VNil ⇔ T) ∧
 (flatPatterns (VCons pat ps) ⇔
    (pat = atomV "hole" ∨ IS_SOME (unquoteV pat)) ∧ flatPatterns ps) ∧
 (flatPatterns _ ⇔ F)
End
Definition flatKeys_def:
 (flatKeys VNil ⇔ T) ∧
 (flatKeys (VCons (VCons (VSym f) (VCons pats VNil)) rest) ⇔
    flatPatterns pats ∧ flatKeys rest) ∧
 (flatKeys _ ⇔ F)
End
Definition flatTape_def:
 (flatTape VNil ⇔ T) ∧
 (flatTape (VCons (VCons key (VCons h VNil)) rest) ⇔
     flatKeys (VCons key h) ∧ flatTape rest) ∧
 (flatTape _ ⇔ F)
End
(* The current reader has no cons/view producers. For a call, a residual
   is either quoted or dynamic. Match the innermost applicable ancestor
   before trying growth, even if a nearer ancestor would trigger growth. *)
Definition drPattern_def:
 drPattern x = if IS_SOME (unquoteV x) then x else atomV "hole"
End
Definition drWeight_def:
 (drWeight (VCons a b) = MIN 1152921504606846975 (1 + drWeight a + drWeight b)) ∧
 (drWeight _ = 1)
End
Definition drEmbed_def:
 (drEmbed 0 a z ⇔ F) ∧
 (drEmbed (SUC n) a z ⇔
    a = z ∨
    case z of
     VCons l r => drWeight a ≤ drWeight z ∧
       ((case a of VCons h d => drEmbed n h l ∧ drEmbed n d r | _ => F) ∨
        drEmbed n a l ∨ drEmbed n a r)
   | VNum (NInt y) =>
       (case a of VNum (NInt x) => (if x < 0 then y < x else x < y) | _ => F)
   | _ => F)
End
Definition drAccept_def:
 drAccept growth a z ⇔ a = z ∨ a = atomV "hole" ∨
    (growth ∧ case (unquoteV a,unquoteV z) of
      (SOME x,SOME y) => drEmbed (parse_depth y) x y | _ => F)
End
Definition drAll_def:
 (drAll growth [] [] ⇔ T) ∧
 (drAll growth (a::xs) (b::ys) ⇔ drAccept growth a b ∧ drAll growth xs ys) ∧
 (drAll _ _ _ ⇔ F)
End
Definition drFind_def:
 (drFind growth fnm ps VNil = NONE) ∧
 (drFind growth fnm ps (VCons key rest) =
    case key of VCons f (VCons pats VNil) =>
      (case parse_args SOME pats of
         SOME old => if f = fnm ∧ drAll growth old ps
                     then SOME old else drFind growth fnm ps rest
       | _ => NONE)
    | _ => NONE) ∧
 (drFind _ _ _ _ = NONE)
End
Definition drEmit_def:
 (drEmit [] [] = SOME []) ∧
 (drEmit (x::xs) (p::ps) =
   OPTION_MAP (λrest. if IS_SOME (unquoteV p) then rest else x::rest) (drEmit xs ps)) ∧
 (drEmit _ _ = NONE)
End
Definition drEdge_def:
 drEdge fnm xs ps reason =
   OPTION_MAP (λargs. packV [atomV "edge";packV [fnm;packV ps];packV args;atomV reason])
              (drEmit xs ps)
End
(* A nontrivial generalization of two quoted pairs creates a shape.
   Leave this to the view-aware rules until those are connected. *)
Definition drGeneral_def:
 drGeneral a b =
   if a = b then SOME a else
   case (unquoteV a,unquoteV b) of
     (SOME (VCons _ _),SOME (VCons _ _)) => NONE
   | _ => SOME (atomV "hole")
End
Definition drWiden_def:
 (drWiden [] [] = SOME []) ∧
 (drWiden (a::xs) (b::ys) =
   OPTION_BIND (drGeneral a b) (λp. OPTION_MAP (CONS p) (drWiden xs ys))) ∧
 (drWiden _ _ = NONE)
End
Definition dispatchReplay_def:
 dispatchReplay fnm xs hist =
   if hist = VNil then drEdge fnm xs (REPLICATE (LENGTH xs) (atomV "hole")) "whistle-generalize"
   else let ps = MAP drPattern xs in
    case drFind F fnm ps hist of
     SOME old => drEdge fnm xs old "fold"
   | NONE =>
      (case drFind T fnm ps hist of
        NONE => drEdge fnm xs ps "drive"
      | SOME old => OPTION_BIND (drWiden old ps)
          (λwide. drEdge fnm xs wide "whistle-generalize"))
End
