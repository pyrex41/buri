(* Invert the actual onlineV3 calls, retaining the computed result. *)
val arithmeticValue27=prove(
 “∀n i a b xs w. run onlineV3 n ^ari [i;a;b;xs] unused=ret (quoteD w) ∧ i ≠ Sym 8 ⇒
   ∃opn. (∀e. makeO i e=Prim opn e) ∧ computeE opn [a;b]=SOME w”,
 inv27 >> rpt gen_tac >> simp [quoteD_def] >> inv "arithmetic" >>
 gvs [makeO_def] >> simp [computeE_def,stepK_def,liftK_def,ret_def]);
val binaryValue27=prove(
 “∀n i a b xs w. run onlineV3 n ^bi [i;a;b;xs] unused=ret (quoteD w) ∧ i ≠ Sym 8 ⇒
   ∃opn. (∀e. makeO i e=Prim opn e) ∧ computeE opn [a;b]=SOME w”,
 inv27 >> rpt gen_tac >> simp [quoteD_def] >> inv "binary" >>
 TRY (irule arithmeticValue27 >> simp [quoteD_def] >> metis_tac []) >>
 gvs [makeO_def,computeE_def,stepK_def,liftK_def,ret_def,equalD_def,truth_def]);
val unaryValue27=prove(
 “∀n i a xs w. run onlineV3 n ^un [i;a;xs] unused=ret (quoteD w) ∧
   MEM i [Sym 19;Sym 20;Sym 37;Sym 58] ⇒
   ∃opn. (∀e. makeO i e=Prim opn e) ∧ computeE opn [a]=SOME w”,
 inv27 >> rpt gen_tac >> simp [quoteD_def] >> inv "unary" >>
 gvs [] >> TRY (Cases_on ‘a’) >> gvs [makeO_def,computeE_def,stepK_def,liftK_def,
 headD_def,tailD_def,pairD_def,numberD_def,ret_def]);
val oneValue27=prove(
 “∀n i a t w. run onlineV3 n ^prim [i;Cell (Cell (Sym 8) (Cell a t)) Nil] unused=ret (quoteD w) ∧
   MEM i [Sym 19;Sym 20;Sym 37;Sym 58] ⇒
   ∃opn. (∀e. makeO i e=Prim opn e) ∧ computeE opn [a]=SOME w”,
 inv27 >> rpt gen_tac >> inv "primitive" >> gvs [quoteD_def] >>
 irule unaryValue27 >> simp [quoteD_def] >> metis_tac []);
val twoValue27=prove(
 “∀n i a t b u w. run onlineV3 n ^prim
   [i;Cell (Cell (Sym 8) (Cell a t)) (Cell (Cell (Sym 8) (Cell b u)) Nil)] unused=ret (quoteD w) ∧
   i ≠ Sym 8 ⇒ ∃opn. (∀e. makeO i e=Prim opn e) ∧ computeE opn [a;b]=SOME w”,
 inv27 >> rpt gen_tac >> inv "primitive" >> gvs [quoteD_def] >>
 irule binaryValue27 >> simp [quoteD_def] >> metis_tac []);
