open HolKernel Parse boolLib bossLib wordsTheory integer_wordTheory integerTheory listTheory;
val _ = new_theory "Specialize";

Datatype:
  datum = Proc num | Nil | Sym num | Num int | Cell datum datum
End
Datatype:
  status = Timeout | Fault datum | OK datum
End
Type answer = “:datum list # status”
Type callback = “:datum -> answer”
Type oracle = “:bool list -> datum list -> callback -> answer”
Type program = “:oracle -> oracle”

Definition ret_def:
  ret v : answer = ([],OK v)
End
Definition bind_def:
  bind (xs,st) (k:callback) =
    case st of OK x => (xs ++ FST (k x), SND (k x))
             | _ => (xs,st)
End
Theorem bind_ret:
  bind (ret x) k = k x
Proof simp [bind_def,ret_def]
QED

Theorem bind_assoc:
  bind (bind x k) h = bind x (λv. bind (k v) h)
Proof
  Cases_on ‘x’ >> Cases_on ‘r’ >> simp [bind_def] >>
  Cases_on ‘k d’ >> Cases_on ‘r’ >> simp [bind_def,APPEND_ASSOC]
QED

Definition effect_def:
  effect x : answer = ([x],OK (Num 0))
End
Definition fail_def:
  fail x : answer = ([],Fault x)
End
Definition truth_def:
  truth b = Sym (if b then 1 else 0)
End
Definition branch_def:
  branch g (x:answer) y =
    if g = Sym 1 then x else if g = Sym 0 then y else fail Nil
End
Definition headD_def:
  headD (Cell x y) = ret x /\ headD z = fail z
End
Definition tailD_def:
  tailD (Cell x y) = ret y /\ tailD z = fail z
End
Definition pairD_def:
  pairD (Cell x y) = ret (Sym 1) /\ pairD z = ret (Sym 0)
End
Definition numberD_def:
  numberD (Num x) = ret (Sym 1) /\ numberD z = ret (Sym 0)
End
Definition equalD_def:
  equalD x y = ret (truth (x = y))
End
Definition fits_def:
  fits (i:int) ⇔ -2305843009213693952 ≤ i ∧ i ≤ 2305843009213693951
End
Definition checked_def:
  checked i = if fits i then ret (Num i) else fail (Sym 1000000)
End
Theorem word_bounds:
  fits i ⇔ integer_word$INT_MIN (:62) ≤ i ∧ i ≤ integer_word$INT_MAX (:62)
Proof
  ‘dimindex (:62) = 62’ by (CONV_TAC (LAND_CONV wordsLib.SIZES_CONV) >> simp []) >> rw [fits_def,integer_wordTheory.INT_MIN,integer_wordTheory.INT_MAX,
      wordsTheory.INT_MIN_def,wordsTheory.INT_MAX_def] >> EVAL_TAC
QED
Theorem fixnum_roundtrip:
  fits i ⇒ w2i (i2w i : 62 word) = i
Proof
  simp [word_bounds,w2i_i2w]
QED
Theorem no_wrap:
  (checked i = ret (Num j)) ⇔ (fits i ∧ j = i)
Proof
  rw [checked_def,ret_def,fail_def] >> metis_tac []
QED
Definition addD_def:
  addD (Num x) (Num y) = checked (x+y) /\ addD a b = fail Nil
End
Definition subD_def:
  subD (Num x) (Num y) = checked (x-y) /\ subD a b = fail Nil
End
Definition mulD_def:
  mulD (Num x) (Num y) = checked (x*y) /\ mulD a b = fail Nil
End
Definition lessD_def:
  lessD (Num x) (Num y) = ret (truth (x<y)) /\ lessD a b = fail Nil
End
Definition unused_def:
  unused (x:datum) = fail Nil
End
Definition forkD_def:
  (forkD (l:program) r f [] = l f []) /\
  (forkD l r f (b::bs) = if b then r f bs else l f bs)
End
Definition run_def:
  (run (p:program) 0 : oracle = (λi xs k. ([],Timeout))) /\
  (run p (SUC n) = p (run p n))
End

Definition accepts_def:
  accepts (p:program) q i j s R ⇔
    R (run p 0) (run q 0) ∧
    (∀f g. R f g ⇒ R (p f) (q g)) ∧
    (∀f g. R f g ⇒ ∀d. g j [d] unused = f i [s;d] unused)
End
Theorem specialization_sound:
  ∀p q i j s R. accepts p q i j s R ⇒
    ∀n d. run q n j [d] unused = run p n i [s;d] unused
Proof
  PURE_REWRITE_TAC [accepts_def] >> rpt strip_tac >>
  ‘∀m. R (run p m) (run q m)’ by (Induct >> metis_tac [run_def]) >>
  metis_tac []
QED

(* Preservation of the entire stream of depth approximants. Any observation
   of this stream, including existence of a result or perpetual timeout,
   can be substituted on either side. *)
Theorem observations_sound:
  accepts p q i j s R ⇒
    ∀d (observe:(num -> answer) -> 'a).
      observe (λn. run q n j [d] unused) =
      observe (λn. run p n i [s;d] unused)
Proof
  strip_tac >> drule specialization_sound >> simp []
QED

(* mixCode and langCode are object-language data. No termination hypothesis
   on mix, optimizer correctness axiom, or assumption about the search. *)
Theorem three_projections:
  accepts lang residual li ri cfg R1 ∧
  accepts mix compiler mi ci langCode R2 ∧
  accepts mix generator mi gi mixCode R3 ⇒
  (∀n d. run residual n ri [d] unused = run lang n li [cfg;d] unused) ∧
  (∀n x. run compiler n ci [x] unused = run mix n mi [langCode;x] unused) ∧
  (∀n y. run generator n gi [y] unused = run mix n mi [mixCode;y] unused)
Proof
  metis_tac [specialization_sound]
QED

(* The input to the next stage must name the emitted program. This additional
   obligation is explicit since decoding syntax is outside the kernel replay. *)
Theorem staged_execution:
  accepts lang residual li ri cfg R1 ∧
  accepts mix compiler mi ci langCode R2 ∧
  accepts mix generator mi gi mixCode R3 ∧
  run generator ng gi [langCode] unused = ([],OK compilerCode) ∧
  run compiler nc ci [cfg] unused = ([],OK residualCode) ∧
  decode compilerCode = (compiler,ci) ∧ decode residualCode = (residual,ri) ⇒
  run mix ng mi [mixCode;langCode] unused = ([],OK compilerCode) ∧
  run mix nc mi [langCode;cfg] unused = ([],OK residualCode) ∧
  (∀n d. run (FST (decode residualCode)) n (SND (decode residualCode)) [d] unused =
         run lang n li [cfg;d] unused)
Proof
  rpt strip_tac >> fs [] >> metis_tac [specialization_sound]
QED
val _ = export_theory();
