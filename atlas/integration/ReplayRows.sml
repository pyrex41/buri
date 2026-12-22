(* Reconstruct both halves of n.drive. Supplied proof nodes never
   choose a branch or provide the value of a static expression. *)
Definition materialReplay_def:
 (materialReplay (VCons name ns) (VCons pat ps) x =
    if name = x then
      if pat = atomV "hole" then SOME x
      else if IS_SOME (unquoteV pat) then SOME pat else NONE
    else materialReplay ns ps x) ∧
 (materialReplay _ _ _ = NONE)
End
Definition branchReplay_def:
 branchReplay read guard left right =
  OPTION_BIND (read guard) (λ(g,proof).
    if g = packV [atomV "q";atomV "true"] then
      OPTION_MAP (λ(y,p). (y, packV [atomV "yes";proof;p])) (read left)
    else if g = packV [atomV "q";atomV "false"] then
      OPTION_MAP (λ(y,p). (y, packV [atomV "no";proof;p])) (read right)
    else OPTION_BIND (read left) (λ(y,p).
         OPTION_MAP (λ(z,q). (packV [atomV "if";g;y;z],
                              packV [atomV "if";proof;p;q])) (read right)))
End
Definition driveReplay_def:
 (driveReplay 0 ns ps hist expr = NONE) ∧
 (driveReplay (SUC n) ns ps hist expr =
    case expr of
     VSym name => OPTION_MAP (λv. (v,atomV "lookup")) (materialReplay ns ps expr)
   | VCons (VSym tag) args =>
       (let read = driveReplay n ns ps hist in
        if tag = t "q" then
           if IS_SOME (unquoteV expr) then SOME (expr,atomV "lit") else NONE
        else if tag = t "if" then
           (case args of VCons g (VCons y (VCons z VNil)) =>
                 branchReplay read g y z | _ => NONE)
        else if tag = t "call" then
           (case args of VCons (VSym fnm) actuals =>
              OPTION_BIND (parse_args read actuals) (λchildren.
               OPTION_MAP (λr. (r,VCons (atomV "dispatch") (packV (MAP SND children))))
                 (dispatchReplay (VSym fnm) (MAP FST children) hist))
            | _ => NONE)
        else OPTION_BIND (parse_args read args) (λchildren.
             OPTION_MAP (λr. (r,VCons (VSym tag) (packV (MAP SND children))))
               (primitiveReplay (VSym tag) (MAP FST children))))
   | _ => NONE)
End
Definition roomReplay_def:
 (roomReplay (VCons d ds) VNil ⇔ T) ∧
 (roomReplay (VCons d ds) (VCons k h) ⇔ roomReplay ds h) ∧
 (roomReplay _ _ ⇔ F)
End
Definition selectReplay_def:
 (selectReplay (VCons (VCons f (VCons ns (VCons body VNil))) ds) fnm ps hist =
    if f = fnm then
       OPTION_BIND (projected ns ps) (λargs.
          OPTION_MAP (λ(r,p). (args,r,p))
            (driveReplay (parse_depth body) ns ps hist body))
    else selectReplay ds fnm ps hist) ∧
 (selectReplay _ _ _ _ = NONE)
End
Definition rebuildReplay_def:
 (rebuildReplay ds VNil = SOME (VNil,VNil)) ∧
 (rebuildReplay ds (VCons (VCons key (VCons h VNil)) rest) =
    case key of
     VCons fnm (VCons ps VNil) =>
       OPTION_BIND (selectReplay ds fnm ps
         (if roomReplay ds h then VCons key h else VNil)) (λ(args,r,p).
        OPTION_MAP (λ(rows,proofs).
          (VCons (packV [key;args;r]) rows,VCons p proofs)) (rebuildReplay ds rest))
    | _ => NONE) ∧
 (rebuildReplay _ _ = NONE)
End
Definition reconstructed_def:
 reconstructed core tape rows proofs ⇔
   case (OPTION_MAP numbers (formsN core),OPTION_MAP numbers (formsN tape)) of
     (SOME ds,SOME ws) => flatTape ws ∧ rebuildReplay ds ws = SOME (rows,proofs)
   | _ => F
End
Theorem reconstructed_unique:
 ∀core tape rs ps rs' ps'.
  reconstructed core tape rs ps ∧ reconstructed core tape rs' ps' ⇒
  rs = rs' ∧ ps = ps'
Proof
 rw [reconstructed_def] >> BasicProvers.EVERY_CASE_TAC >> fs []
QED
Definition replayProof_def:
 replayProof core ir proof tape ⇔
    case (OPTION_MAP numbers (formsN ir),OPTION_MAP numbers (formsN proof)) of
      (SOME (VCons entry (VCons rows VNil)),
       SOME (VCons tag (VCons key (VCons proofs VNil)))) =>
        tag = atomV "atlas-v3" ∧ key = entry ∧ reconstructed core tape rows proofs
    | _ => F
End

Theorem replay_head:
 ∀ds f ps h rest rows proofs.
  rebuildReplay ds (VCons (packV [packV [f;ps];h]) rest) = SOME (rows,proofs) ⇒
  ∃args body p rs qs.
    selectReplay ds f ps
      (if roomReplay ds h then VCons (packV [f;ps]) h else VNil) =
        SOME (args,body,p) ∧
    rows = VCons (packV [packV [f;ps];args;body]) rs ∧
    proofs = VCons p qs ∧ rebuildReplay ds rest = SOME (rs,qs)
Proof
 simp [packV_def,rebuildReplay_def] >>
 rpt gen_tac >> BasicProvers.EVERY_CASE_TAC >> fs [pairTheory.EXISTS_PROD] >> metis_tac []
QED

(* The validator row payload is the same value replayed from the tape. Keep
   this exposed so downstream bundle proofs can consume the decoded rows
   without reparsing or silently choosing a second row list. *)
Theorem replayProof_rows:
 ∀core ir proof tape.
  replayProof core ir proof tape ⇒
  ∃entry rows tag key proofs.
    OPTION_MAP numbers (formsN ir) = SOME (VCons entry (VCons rows VNil)) ∧
    OPTION_MAP numbers (formsN proof) =
      SOME (VCons tag (VCons key (VCons proofs VNil))) ∧
    tag = atomV "atlas-v3" ∧ key = entry ∧
    reconstructed core tape rows proofs
Proof
 rw [replayProof_def] >> BasicProvers.EVERY_CASE_TAC >> fs [] >> metis_tac []
QED
