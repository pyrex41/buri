val member=Define ‘
 (containsR e []=EBool F) ∧
 (containsR e (k::ks)=EIf (ECall [1] [e;litB k]) (EBool T) (containsR e ks))’;
val support=Define ‘checkEdgesR ks =
 EIf (ECall [1] [EVar [0];ENil]) (EBool T)
  (EIf (containsR (ECall [2] [ECall [2] [EVar [0]]]) ks)
   (ECall [11] [ECall [3] [EVar [0]]]) (EBool F))’;
