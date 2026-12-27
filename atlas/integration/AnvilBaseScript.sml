open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory
     buriKLControlTheory buriKLMetatheoryTheory buriKLExamplesTheory
     AnvilParseTheory;
val _ = new_theory "AnvilBase";

(* Parse unsigned and signed decimal literals before calling Buri's KLambda parser. *)
Definition decimal_def:
  decimal (ds:num list) =
    FOLDL (λn d. 10*n+(d-48)) 0 ds
End

Definition numbers_def:
  (numbers (VCons a b) = VCons (numbers a) (numbers b)) ∧
  (numbers (VSym s) =
    case s of
      [] => VSym []
    | c::cs =>
        if c = 45 ∧ cs ≠ [] ∧ EVERY (λd. 48 ≤ d ∧ d ≤ 57) cs
        then VNum (NInt (-( &(decimal cs) )))
        else if EVERY (λd. 48 ≤ d ∧ d ≤ 57) (c::cs)
        then VNum (NInt (&(decimal (c::cs))))
        else VSym (c::cs)) ∧
  (numbers v = v)
End

Definition installDefs_def:
  (installDefs [] body = body) ∧
  (installDefs ((f,ps,e)::ds) body =
    ELet (t "installed") (EDefun f ps e) (installDefs ds body))
End

Definition go_env_def:
  go_env fuel rho e w = run P0 respond quiet (λw. w) fuel
    <| ctl := Eval rho e; kont := []; mem := s0 |> w
End

Definition fo_val_def:
  (fo_val (VNum (NInt _)) ⇔ T) ∧
  (fo_val (VSym _) ⇔ T) ∧
  (fo_val (VStr _) ⇔ T) ∧
  (fo_val (VBool _) ⇔ T) ∧
  (fo_val VNil ⇔ T) ∧
  (fo_val (VCons a b) ⇔ fo_val a ∧ fo_val b) ∧
  (fo_val _ ⇔ F)
End

Definition kl_list_def:
  (kl_list [] = VNil) ∧
  (kl_list (x::xs) = VCons x (kl_list xs))
End

Definition findDef_def:
  (findDef nm [] = NONE) ∧
  (findDef nm ((f,ps,e)::ds) =
    if f = of_string nm then SOME (f,ps,e) else findDef nm ds)
End

Definition parseDefForm_def:
  parseDefForm v =
    case buriKLParse$parse [] (numbers v) of
      SOME (EDefun f ps e) => SOME (f,ps,e)
    | _ => NONE
End

Definition parseHopList_def:
  (parseHopList VNil = SOME []) ∧
  (parseHopList (VCons item rest) =
    case item of
      VCons (VSym p) args =>
        if p = of_string "hop" then
          case args of
            VCons (VSym _) (VCons a (VCons b VNil)) =>
              (case (parseDefForm a, parseDefForm b, parseHopList rest) of
                 (SOME da, SOME db, SOME hs) => SOME ((da,db)::hs)
               | _ => NONE)
          | _ => NONE
        else if p = of_string "sim" ∨ p = of_string "egraph-rewrites" then
          parseHopList rest
        else NONE
    | _ => NONE) ∧
  (parseHopList _ = NONE)
End

Definition findTargetHops_def:
  (findTargetHops nm VNil = NONE) ∧
  (findTargetHops nm (VCons (VCons (VSym tg) rest_item) rest) =
    if tg = of_string "datatypes" ∨ tg = of_string "laws" then
      findTargetHops nm rest
    else if tg = of_string "target" then
      case rest_item of
        VCons (VSym fn) hops =>
          if fn = of_string nm then parseHopList hops
          else findTargetHops nm rest
      | _ => NONE
    else NONE) ∧
  (findTargetHops _ (VCons _ _) = NONE) ∧
  (findTargetHops _ _ = NONE)
End

Definition findTargetHopsV3_def:
  (findTargetHopsV3 nm VNil = NONE) ∧
  (findTargetHopsV3 nm (VCons (VCons (VSym tg) rest_item) rest) =
    if tg = of_string "meta" ∨ tg = of_string "datatypes" ∨
       tg = of_string "laws" ∨ tg = of_string "b-theory" then
      findTargetHopsV3 nm rest
    else if tg = of_string "targets" then
      findTargetHops nm rest_item
    else NONE) ∧
  (findTargetHopsV3 _ (VCons _ _) = NONE) ∧
  (findTargetHopsV3 _ _ = NONE)
End

Definition parseTargetHops_def:
  parseTargetHops nm bytes =
    case formsListN bytes of
      SOME (VCons (VCons (VSym hdr) body) VNil) =>
        if hdr = of_string "cert-v1" ∨ hdr = of_string "cert-v2"
        then findTargetHops nm body
        else if hdr = of_string "cert-v3"
        then findTargetHopsV3 nm body
        else NONE
    | _ => NONE
End

(* Generic relational hop-chain composition for arbitrary equivalence/refinement relations. *)
Definition hopChainRel_def:
  (hopChainRel R s e [] ⇔ (s = e)) ∧
  (hopChainRel R s e ((a,b)::hs) ⇔
    (s = a) ∧ R a b ∧ hopChainRel R b e hs)
End

Theorem hopChainRel_trans:
  ∀R hs s e.
    (∀x. R x x) ∧
    (∀x y z. R x y ∧ R y z ⇒ R x z) ∧
    hopChainRel R s e hs ⇒
    R s e
Proof
  gen_tac >> Induct_on ‘hs’ >> rpt strip_tac
  >- fs [hopChainRel_def]
  >> Cases_on ‘h’ >> fs [hopChainRel_def] >> metis_tac []
QED

(* ------------------------------------------------------------------ *)
(* Tau-reachability infrastructure                                     *)
(* ------------------------------------------------------------------ *)

Inductive tau_reach:
  (∀c. tau_reach 0 c c) ∧
  (∀k c1 c2 c3. next P0 c1 = MTau c2 ∧ tau_reach k c2 c3 ⇒ tau_reach (SUC k) c1 c3)
End

Theorem tau_reach_trans:
  ∀k1 c1 c2. tau_reach k1 c1 c2 ⇒ ∀k2 c3. tau_reach k2 c2 c3 ⇒ tau_reach (k1 + k2) c1 c3
Proof
  Induct_on ‘tau_reach’ >> rpt strip_tac
  >- simp []
  >> rw [ADD_CLAUSES] >> irule (cj 2 tau_reach_rules) >> simp [] >> metis_tac []
QED

Theorem tau_reach_step:
  ∀c1 c2 c3. next P0 c1 = MTau c2 ⇒ (∃k. tau_reach k c2 c3) ⇒ ∃k. tau_reach k c1 c3
Proof
  rpt strip_tac >> qexists_tac ‘SUC k’ >> irule (cj 2 tau_reach_rules) >> simp [] >> metis_tac []
QED

Theorem tau_reach_refl_ex:
  ∃k. tau_reach k c c
Proof
  qexists_tac ‘0’ >> irule (cj 1 tau_reach_rules)
QED

Theorem tau_reach_eq_refl:
  ∀c1 c2. c1 = c2 ⇒ ∃k. tau_reach k c1 c2
Proof
  rpt strip_tac >> simp [tau_reach_refl_ex]
QED

Theorem tau_reach_trans_ex:
  ∀c1 c2 c3. (∃k. tau_reach k c1 c2) ⇒ (∃k. tau_reach k c2 c3) ⇒ ∃k. tau_reach k c1 c3
Proof
  rpt strip_tac >> metis_tac [tau_reach_trans]
QED

Theorem add_trace_nil:
  ∀v. add_trace [] v = v
Proof
  Cases >> simp [add_trace_def]
QED

Theorem tau_reach_run:
  ∀k c1 c2. tau_reach k c1 c2 ⇒
    ∀n w. run P0 respond quiet (λw. w) (k + n) c1 w =
          run P0 respond quiet (λw. w) n c2 w
Proof
  Induct_on ‘tau_reach’ >> rpt strip_tac
  >- simp []
  >> simp [ADD_CLAUSES]
  >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [run_def]))
  >> simp [cnext_def, quiet_def, trace_of_def, add_trace_nil]
QED

(* ------------------------------------------------------------------ *)
(* Equality reflexivity for first-order KLambda values                 *)
(* ------------------------------------------------------------------ *)

Theorem text_eqb_refl':
  ∀s. text_eqb s s = T
Proof
  Induct >> simp [text_eqb_def]
QED

Theorem fo_val_eq_go_refl:
  ∀v f. fo_val v ⇒ eq_go P0 [] f v v = SOME T
Proof
  Induct >> rpt strip_tac >> fs [fo_val_def]
  >- (Cases_on ‘k’ >> fs [fo_val_def, eq_go_def, num_cmp_def])
  >- simp [eq_go_def, text_eqb_refl']
  >- simp [eq_go_def]
  >- simp [eq_go_def, text_eqb_refl']
  >- simp [eq_go_def]
  >- simp [eq_go_def]
QED

Theorem fo_val_kl_eq_refl:
  ∀v. fo_val v ⇒ kl_eq P0 [] v v = SOME T
Proof
  rpt strip_tac >> simp [kl_eq_def, eq_depth_def, fo_val_eq_go_refl]
QED

Theorem kl_list_fo_val:
  ∀xs. EVERY fo_val xs ⇒ fo_val (kl_list xs)
Proof
  Induct >> simp [kl_list_def, fo_val_def]
QED

(* ------------------------------------------------------------------ *)
(* Integer zero-comparison helpers for fast computeLib stepping        *)
(* ------------------------------------------------------------------ *)

Theorem int_of_num_suc_eq_0:
  ∀n. (&(SUC n) = (0:int)) ⇔ F
Proof
  intLib.ARITH_TAC
QED

Theorem int_of_num_0_eq_suc:
  ∀n. ((0:int) = &(SUC n)) ⇔ F
Proof
  intLib.ARITH_TAC
QED

val _ = export_theory();
