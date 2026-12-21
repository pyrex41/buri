open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open ShapeWireTheory ShapeGapTheory;
val _=new_theory "ShapeReplay";
(* No deserialization of a theorem or user-supplied formula. Each token
   directs one kernel-checked constructor at the independently fixed goal. *)
fun decode ("pair"::xs) =
 let val (a,ys)=decode xs val (b,zs)=decode ys
 in (irule holds_pair >> conj_tac >| [a,b],zs) end
 | decode ("wild"::xs) = (irule holds_any,xs)
 | decode ("exact"::xs) = (irule holds_literal,xs)
 | decode _ = raise Fail "invalid shape proof";
val stream=TextIO.openIn "shape.trace";
val (intro,[])=decode (String.tokens Char.isSpace (TextIO.inputAll stream));
val _=TextIO.closeIn stream;
Theorem thorn_intro:
 holds (shapeD (quoteD s) (Sym 9)) (Cell s x)
Proof intro
QED
Definition instantiateS_def:
 (instantiateS (Cell (Sym 86) (Cell p (Cell q Nil))) (Cell x y) =
    Cell (instantiateS p x) (instantiateS q y)) ∧
 (instantiateS (Cell (Sym 8) (Cell x Nil)) v = x) ∧
 (instantiateS p v = v)
End
Theorem reconstructS:
 ∀p v. holds p v ⇒ instantiateS p v = v
Proof ho_match_mp_tac holds_ind >> simp [instantiateS_def,shapeD_def,quoteD_def]
QED
Theorem knownS:
 holds (shapeD (quoteD s) t) v ⇒ ∃y. v = Cell s y
Proof
 PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [shapeD_def,quoteD_def] >>
 rpt strip_tac >> gvs [] >> qpat_x_assum ‘holds (Cell _ _) _’ mp_tac >>
 PURE_ONCE_REWRITE_TAC [holds_cases] >> simp [shapeD_def,quoteD_def] >> metis_tac []
QED
Theorem calleeS:
 holds (shapeD (quoteD s) t) v ⇒
 cert6 p q N [(57,v)] pickBody r (Lit s)
Proof
 strip_tac >> drule knownS >> strip_tac >> gvs [pickBody_def] >>
 irule cert6_computed >> qexists_tac ‘s’ >> reverse conj_tac
 >- (irule pure5_leaf >> simp [leaf_def]) >>
 irule pure5_prim >> qexists_tac ‘Cell (Cell s y) Nil’ >>
 simp [argsK_def,stepK_def,liftK_def,headD_def,ret_def] >>
 irule pure5_pair >> conj_tac >> irule pure5_leaf >> simp [leaf_def]
QED
Theorem actual_calleeS:
 cert6 fullS (slimS s) N [(57,Cell s x)] pickBody [(57,Cell s x)] (Lit s)
Proof metis_tac [thorn_intro,calleeS]
QED
Theorem executionS:
 ∀n. evalK fullS n [(113,s);(36,x)] beforeS w =
     evalK (slimS s) n [(36,x)] (afterS s) w
Proof
 gen_tac >> NTAC 9 (Cases_on ‘n’ >> simp [evalK_def,beforeS_def,afterS_def,packet_def,eff6_def,
  fullS_def,slimS_def,ALOOKUP_def,nextK_def,argsK_def,stepK_def,liftK_def,
  effect_def,headD_def,ret_def,pickBody_def] >> TRY (rename1 ‘evalK _ n _ _ _’))
QED
val _=export_theory();

