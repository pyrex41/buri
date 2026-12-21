open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory;
val _=new_theory "Order";
(* Lam labels are assigned by the linker in preorder. Raw lambdas have
   binders but no site field. Check the labels on the exact decoded code. *)
Definition locations_def:
 (locations (Lam i arg b) = i::locations b) ∧
 (locations (Invoke f a) = locations f ++ locations a) ∧
 (locations (Prim op a) = locations a) ∧
 (locations (Named k a) = locations a) ∧
 (locations (IfK a b c) = locations a ++ locations b ++ locations c) ∧
 (locations (SeqK a b) = locations a ++ locations b) ∧
 (locations (More a b) = locations a ++ locations b) ∧
 (locations (Local x a b) = locations a ++ locations b) ∧
 (locations (Trap a b) = locations a ++ locations b) ∧
 (locations (View a) = locations a) ∧
 (locations (Edge k a) = locations a) ∧
 (locations _ = [])
End
Definition ordered_def:
 ordered (code:functions) ⇔
  let sites = FLAT (MAP (λ(i,ps,e). locations e) code)
  in sites = GENLIST I (LENGTH sites)
End
val _=export_theory();
