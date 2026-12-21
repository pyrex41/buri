open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory
 HeapTheory RetimingTheory DialogTheory Pure5Theory GuardedTheory BackEdge4Theory RawTheory
 ActiveKeysTheory ActiveSearchTheory Vector6Theory Pruning6Theory Call6Theory Dispatch5Theory Selection5Theory
 ReconstructTheory AllocationKeysTheory ContractTheory ContractCallTheory RepairFTheory;
open Inter6Theory ShapeGapTheory ShapeWireTheory ContractCaptureTheory ContractDriverTheory Gap5Theory
 MixedFTheory SiteITheory AgendaFTheory WitnessFTheory GapGTheory SynthGTheory EntryGTheory
 RowsGTheory RetainedGTheory;
open ColumnsETheory;
val _=new_theory "VectorH";
Definition termH_def:
 termH p q N l r y a b ⇔ certPlus p q N l a r b ∧
 (∀v. y = quoteD v ⇒ pure5 l a v)
End
Inductive argsH:
[~nil:] argsH p q N l r Nil (Lit Nil) (Lit Nil)
[~cons:] termH p q N l r y a b ∧ argsH p q N l r ys u v ⇒
 argsH p q N l r (Cell y ys) (More a u) (More b v)
End
Theorem args_certH:
 ∀ys a b. argsH p q N l r ys a b ⇒ certPlus p q N l a r b
Proof
 ho_match_mp_tac (Q.SPECL [‘p’,‘q’,‘N’,‘l’,‘r’] argsH_ind) >> simp [termH_def] >>
 conj_tac >- (irule certPlus_value >> simp [leaf_def]) >> metis_tac [certPlus_pair]
QED
Theorem args_planH:
 ∀ys ps a bs. LIST_REL literalOnlyE ys ps ∧ argsH p q N l r (enc ys) a (spine5 bs) ⇒
 ∃obs. plan6 l ps a (spine5 (prune ps bs)) obs ∧
 (∀x y. MEM (x,y) obs ⇒ certPlus p q N l x r y)
Proof
 Induct >> Cases_on ‘ps’ >> Cases_on ‘bs’ >>
 simp [enc_def,Once argsH_cases,spine5_def,prune_def] >> rpt strip_tac >> gvs []
 >- (qexists_tac ‘[]’ >> simp [plan6_end6]) >>
 res_tac >> rw [spine5_def]
 >- (fs [literalOnlyE_def,staticD_def,termH_def] >> gvs [] >>
     metis_tac [plan6_omit])
 >> fs [termH_def] >> metis_tac [plan6_keep,MEM,pairTheory.PAIR_EQ]
QED
Definition entailsH_def:
 entailsH ps rest ⇔ ∀vs. LIST_REL fits6 ps vs ∧ satC (inferG rest) (enc (prune ps vs)) ⇒ LIST_REL holds ps vs
End
Theorem dispatchH:
 zipG r d = SOME recs ∧ MEM (enc [Sym i;enc ps]) (MAP FST recs) ∧
 ALOOKUP src i = SOME (xs,a) ∧ LENGTH xs = LENGTH ps ∧
 ALOOKUP dst (names i ps) = SOME (prune ps xs,b) ∧
 LIST_REL literalOnlyE ys ps ∧
 argsH src dst (graphG src dst names r d) l t (enc ys) args (spine5 bs) ∧
 entailsH ps (spine5 (prune ps bs)) ⇒
 certPlus src dst (graphG src dst names r d) l (Named i args) t
   (Named (names i ps) (spine5 (prune ps bs)))
Proof
 strip_tac >> drule_all args_planH >> strip_tac >>
 irule certPlus_retained >> qexistsl_tac [‘a’,‘b’,‘obs’,‘ps’,‘xs’] >>
 simp [] >> rpt strip_tac >> fs [entailsH_def] >>
 simp [graphG_def] >> metis_tac []
QED
val _=export_theory();
