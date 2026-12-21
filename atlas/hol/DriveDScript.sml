open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory WorldBijectionTheory WorldLogicTheory AllocationIRTheory;

open SourceDTheory OriginDTheory Link6Theory RawTheory ActiveKeysTheory;
val _=new_theory "DriveD";
(* A projection of driving decisions onto allocation provenance alone.
   No semantic licence to fold or discard arguments is implied. *)
Inductive routeD:
[~lookup:] routeD F z (Sym i) (Sym j)
[~constant:] routeD F z x (quoteD v)
[~view:] routeD F z (Sym i) (enc [Sym 38;pat;Sym j])
[~abstract:]
 routeD F (Cell (Num 0) z) a b ⇒
 routeD F z (enc [Sym 167;p;Sym i;a])
   (enc [Sym 167;quoteD (enc [p;z]);Sym i;b])
[~yes:]
 routeD F (Cell (Num 1) z) a b ⇒ routeD F z (enc [Sym 15;c;a;e]) b
[~no:]
 routeD F (Cell (Num 2) z) e b ⇒ routeD F z (enc [Sym 15;c;a;e]) b
[~branch:]
 routeD F (Cell (Num 0) z) c d ∧ routeD F (Cell (Num 1) z) a b ∧
 routeD F (Cell (Num 2) z) e f ⇒
 routeD F z (enc [Sym 15;c;a;e]) (enc [Sym 15;d;b;f])
[~dispatch:]
 routeD T z xs ys ⇒ routeD F z (Cell (Sym 5) (Cell name xs))
  (enc [Sym 39;key;ys;why])
[~operator:]
 ¬MEM i [8;167;15;5;38;39] ∧ routeD T z xs ys ⇒
 routeD F z (Cell (Sym i) xs) (Cell (Sym i) ys)
[~endargs:] routeD T z Nil Nil
[~keep:]
 routeD F (Cell (Num 0) z) a b ∧ routeD T (Cell (Num 1) z) xs ys ⇒
 routeD T z (Cell a xs) (Cell b ys)
[~drop:]
 routeD T (Cell (Num 1) z) xs ys ⇒ routeD T z (Cell a xs) ys
End
Theorem route_originD:
 ∀args z x y. routeD args z x y ⇒
 ∀path. MEM path (liveD (if args then ArgsD else NodeD) y) ⇒
 MEM path (sourceD (if args then ChildrenD else BodyD) z x)
Proof
 ho_match_mp_tac routeD_ind >>
 simp [sourceD_def,liveD_def,enc_def,top6_def,quoteD_def] >>
 rpt strip_tac >> gvs [] >> metis_tac []
QED
Theorem routed_checkedD:
 routeD F z x y ⇒ checkedD z x y
Proof simp [checkedD_def,EVERY_MEM] >> metis_tac [route_originD]
QED

open LocalShapeTheory RowsShapeTheory Work5Theory AllocationKeysTheory RegistryDTheory pred_setTheory;
Theorem surface_routeD:
 ∀z u y c. surfaceS z u y c ⇒ routeD F z (coreS u) y
Proof
 ho_match_mp_tac surfaceS_ind >> simp [coreS_def,routeD_constant,routeD_abstract] >>
 rpt strip_tac >> simp [enc_def] >>
 TRY (irule routeD_operator >> simp [routeD_keep,routeD_endargs] >> NO_TAC) >>
 match_mp_tac (SIMP_RULE (srw_ss()) [enc_def] routeD_dispatch) >> simp [routeD_endargs]
QED
Theorem routed_onlineD:
 local5 p next a f g d ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ∧
 (∀k h. (k,h) ∈ a ⇒ routeD F (root k) (source k) (g k h)) ⇒
 ∃out. (∀z. acalls [F;F;F;F;F] [enc p;s] z ⇔
           z = enc [rootKey s;recordsD f g out;certs5 d out]) ∧
 ALL_DISTINCT (MAP FST out) ∧ uniqueSites (idsD (registry6 g out)) ∧
 (∀k h path. MEM (k,h) out ∧ MEM path (liveD NodeD (g k h)) ⇒
 MEM path (sourceD BodyD (root k) (source k)) ∧
 INDEX_OF path (registry6 g out) = SOME (idsD (registry6 g out) path))
Proof
 strip_tac >> drule_all online_bundle >> strip_tac >>
 qexists_tac ‘out’ >> simp [uniqueD] >> fs [SUBSET_DEF] >>
 metis_tac [routed_checkedD,checked_registryD]
QED
val _=export_theory();
