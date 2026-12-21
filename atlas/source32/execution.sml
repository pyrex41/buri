open HolKernel Parse boolLib bossLib listTheory optionTheory stringTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLMetatheoryTheory
     AtlasSourceTheory AtlasSourceParseTheory;
val _=new_theory "AtlasSourceExecution";
Definition installedS_def:
 installedS s ds=FOLDL (λm (f,ps,e). install_fun m f ps e) s ds
End
Definition installsS_def:
 (installsS P rho k s [] m ⇔ m=s) ∧
 (installsS P rho k s ((f,ps,e)::ds) m ⇔
   next P <|ctl:=Eval rho (EDefun f ps e);kont:=k;mem:=s|> =
    MTau <|ctl:=Ret (VSym f);kont:=k;mem:=install_fun s f ps e|> ∧
   installsS P rho k (install_fun s f ps e) ds m)
End
Theorem install_steps:
 ∀ds s P rho k. EVERY (λ(f,ps,e). nodupb ps) ds ⇒
 installsS P rho k s ds (installedS s ds)
Proof
 Induct >- simp [installedS_def,installsS_def] >> gen_tac >>
 PairCases_on ‘h’ >> rw [installsS_def,installedS_def,next_def,eval_move_def] >> fs [installedS_def]
QED
val dsTh=EVAL “decodeS psFile”;
Theorem source_install:
 ∃ds. fromShen=SOME ds ∧ LENGTH ds=10 ∧
 ∀s P rho k. installsS P rho k s ds (installedS s ds)
Proof
 ‘∃ds. fromShen=SOME ds ∧ LENGTH ds=10 ∧ EVERY (λ(f,ps,e). nodupb ps) ds’ by
 (PURE_REWRITE_TAC [CONJUNCT1 source_parse,dsTh] >> simp [] >> EVAL_TAC) >>
 metis_tac [install_steps]
QED
(* The runtime prefix represents the library that precedes these bindings
   in machineU. Execution is Búri's own run, with no restriction on fuel. *)
Definition runDefsS_def:
 runDefsS ds pre s rho k P respond pending tick fuel w =
  buriKLMetatheory$run P respond pending tick fuel
   <|ctl:=Eval rho (ECall (of_string "cc.verify")
     [EVar [0];EVar [1];EVar [2];EVar [3];EVar [4]]);
     kont:=k;mem:=s with gfuns:=pre ++ (MAP (λ(f,ps,e). (f,FUser ps e)) ds ++ s.gfuns)|> w
End
Theorem source_run:
 ∃ds. fromShen=SOME ds ∧ LENGTH ds=10 ∧
  ∀pre s rho k P respond pending tick fuel w.
   runDefsS ds pre s rho k P respond pending tick fuel w =
   runDefsS (THE (decodeS psFile)) pre s rho k P respond pending tick fuel w
Proof
 strip_assume_tac source_install >> qexists_tac ‘ds’ >>
 PURE_REWRITE_TAC [GSYM (CONJUNCT1 source_parse)] >> simp []
QED
Theorem installed_order:
 ∀ds s. installedS s (REVERSE ds) =
   s with gfuns:=MAP (λ(f,ps,e). (f,FUser ps e)) ds ++ s.gfuns
Proof
 Induct >- simp [installedS_def] >> gen_tac >> PairCases_on ‘h’ >>
 fs [installedS_def,rich_listTheory.FOLDL_APPEND,install_fun_def] >>
 simp [store_component_equality]
QED
Theorem source_table:
 ∃ds. fromShen=SOME ds ∧ LENGTH ds=10 ∧
 ∀s P rho k. installsS P rho k s (REVERSE ds)
   (s with gfuns:=MAP (λ(f,ps,e). (f,FUser ps e)) ds ++ s.gfuns)
Proof
 ‘∃ds. fromShen=SOME ds ∧ LENGTH ds=10 ∧ EVERY (λ(f,ps,e). nodupb ps) ds’ by
 (PURE_REWRITE_TAC [CONJUNCT1 source_parse,dsTh] >> simp [] >> EVAL_TAC) >>
 qexists_tac ‘ds’ >> simp [GSYM installed_order] >>
 rpt gen_tac >> irule install_steps >> simp []
QED
val _=export_theory();
