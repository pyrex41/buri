open HolKernel Parse boolLib bossLib listTheory optionTheory
     buriKLSyntaxTheory buriKLValueTheory;
val _ = new_theory "AtlasArguments";

Datatype:
  arg_pattern = Static value | Hole | Both arg_pattern arg_pattern
End
Definition fitsArgs_def:
 (fitsArgs (Static s) x ⇔ x = s) ∧
 (fitsArgs Hole x ⇔ T) ∧
 (fitsArgs (Both a b) x ⇔
   case x of VCons h d => fitsArgs a h ∧ fitsArgs b d | _ => F)
End

Theorem match_both:
 ∀p q a b. fitsArgs p a ∧ fitsArgs q b ⇒ fitsArgs (Both p q) (VCons a b)
Proof simp [fitsArgs_def]
QED
Theorem match_static:
 ∀a. fitsArgs (Static a) a
Proof simp [fitsArgs_def]
QED
Theorem match_any:
 ∀a. fitsArgs Hole a
Proof simp [fitsArgs_def]
QED

(* Only these three inference constructors may be requested. *)
fun reconstruct ("pair"::xs) =
  let val (left,ys) = reconstruct xs
      val (right,zs) = reconstruct ys
  in (irule match_both >> conj_tac >| [left,right],zs) end
  | reconstruct ("exact"::xs) = (irule match_static,xs)
  | reconstruct ("wild"::xs) = (irule match_any,xs)
  | reconstruct _ = raise Fail "unknown or truncated Atlas argument trace";
val f = TextIO.openIn "arguments.trace";
val data = TextIO.inputN (f,257) before TextIO.closeIn f;
val _ = if size data > 256 then raise Fail "oversized argument trace" else ();
val (tactic,rest) = reconstruct (String.tokens Char.isSpace data);
val _ = if null rest then () else raise Fail "trailing argument trace";
val _ = save_thm ("static_dynamic_arguments",prove(
 “∀s x. fitsArgs (Both (Static s) (Both Hole (Static VNil)))
                 (VCons s (VCons x VNil))”,rpt gen_tac >> tactic));
val _ = export_theory();
