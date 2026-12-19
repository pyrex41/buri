open HolKernel Parse boolLib bossLib arithmeticTheory;
val _ = new_theory "buriPackageDemo";
val goals = [
  ("Demo.reflexive", ``!x:num. x = x``),
  ("Demo.transitive", ``!x y z:num. x = y /\ y = z ==> x = z``)
];
val _ = buriTerm.emit "" goals;
val _ = export_theory();
