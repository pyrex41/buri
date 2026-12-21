open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory
 MachineTheory LinkTheory CoreReadTheory RawTheory KeysTheory SearchTheory
 KeySoundTheory AllKeysTheory SyntaxRowsTheory;
val _=new_theory "SymbolicRows";
(* One finite proof over the pattern environment replaces a family of
   proofs parameterized by runtime values. Lookup respects shadowing. *)
Definition realizes_def:
 realizes ctx l r ⇔ ∀x p. ALOOKUP ctx x = SOME p ⇒
  ∃v. ALOOKUP l x = SOME v ∧ holds p v ∧ (¬staticD p ⇒ ALOOKUP r x = SOME v)
End
Theorem realize_zip:
 ∀ps us vs. LENGTH us = LENGTH ps ∧ LIST_REL holds ps vs ⇒
 realizes (ZIP (us,ps)) (ZIP (us,vs)) (ZIP (prune ps us,prune ps vs))
Proof
 Induct >> Cases_on ‘us’ >> simp [realizes_def,ALOOKUP_def] >>
 rpt strip_tac >> gvs [prune_def,ALOOKUP_def] >>
 first_x_assum (qspecl_then [‘t’,‘ys’] mp_tac) >>
 Cases_on ‘staticD h'’ >> Cases_on ‘h=x’ >> gvs [realizes_def,ALOOKUP_def] >> metis_tac []
QED
Theorem literal_value:
 holds (quoteD x) y ⇒ y = x
Proof simp [Once holds_cases,quoteD_def,shapeD_def]
QED
Inductive known_value:
[~static:] ALOOKUP ctx x = SOME (quoteD v) ⇒ known_value ctx (Var x) v
[~literal:] known_value ctx (Quoted v) v
[~nil:] known_value ctx (Lit Nil) Nil
[~more:] known_value ctx a u ∧ known_value ctx b vs ⇒
 known_value ctx (More a b) (Cell u vs)
[~prim:] known_value ctx a vs ∧ operate p (values vs) = ret v ⇒
 known_value ctx (Prim p a) v
End
Theorem known_fixed:
 ∀a v. known_value ctx a v ⇒ realizes ctx l r ⇒ fixed l a v
Proof
 ho_match_mp_tac known_value_ind >> simp [fixed_quote,fixed_nil] >>
 rpt strip_tac
 >- (irule fixed_var >> fs [realizes_def] >> metis_tac [literal_value])
 >- metis_tac [fixed_more] >>
 metis_tac [fixed_prim]
QED
Inductive template:
[~const:] known_value ctx a v ⇒ template dst deps ctx NONE a (Quoted v)
[~var:] ALOOKUP ctx idnum = SOME pat ∧ ¬staticD pat ⇒
 template dst deps ctx NONE (Var idnum) (Var idnum)
[~view:] template dst deps ctx NONE a x ⇒ template dst deps ctx NONE a (View x)
[~nil:] template dst deps ctx NONE (Lit Nil) (Lit Nil)
[~more:] template dst deps ctx NONE a x ∧ template dst deps ctx NONE b y ⇒
 template dst deps ctx NONE (More a b) (More x y)
[~prim:] template dst deps ctx NONE a x ⇒
 template dst deps ctx NONE (Prim op a) (Prim op x)
[~seq:] template dst deps ctx NONE a x ∧ template dst deps ctx NONE b y ⇒
 template dst deps ctx NONE (SeqK a b) (SeqK x y)
[~yes:] known_value ctx c (Sym 1) ∧ template dst deps ctx NONE a x ⇒
 template dst deps ctx NONE (IfK c a b) x
[~no:] known_value ctx c (Sym 0) ∧ template dst deps ctx NONE b y ⇒
 template dst deps ctx NONE (IfK c a b) y
[~cond:] template dst deps ctx NONE c z ∧ template dst deps ctx NONE a x ∧
 template dst deps ctx NONE b y ⇒ template dst deps ctx NONE (IfK c a b) (IfK z x y)
[~call:] MEM (enc [Sym i;enc ps]) deps ∧ dst (enc [Sym i;enc ps]) = j ∧
 template dst deps ctx (SOME ps) a x ⇒ template dst deps ctx NONE (Named i a) (Edge j x)
[~empty:] template dst deps ctx (SOME []) (Lit Nil) (Lit Nil)
[~erase:] known_value ctx a v ∧ template dst deps ctx (SOME ps) b y ⇒
 template dst deps ctx (SOME (quoteD v::ps)) (More a b) y
[~keep:] template dst deps ctx NONE a x ∧ template dst deps ctx (SOME ps) b y ⇒
 template dst deps ctx (SOME (Sym 9::ps)) (More a b) (More x y)
[~shape:] ALOOKUP ctx idnum = SOME (shapeD p q) ∧ template dst deps ctx (SOME ps) b y ⇒
 template dst deps ctx (SOME (shapeD p q::ps)) (More (Var idnum) b) (More (Var idnum) y)
End
Theorem template_sound:
 ∀mode a b. template dst deps ctx mode a b ⇒
 realizes ctx l r ⇒ syntax dst deps l r mode a b
Proof
 ho_match_mp_tac template_ind >> rpt strip_tac
 >- metis_tac [syntax_constant,known_fixed,fixed_quote]
 >- (fs [realizes_def] >> metis_tac [syntax_constant,fixed_var])
 >- metis_tac [syntax_view]
 >- metis_tac [syntax_constant,fixed_nil]
 >- metis_tac [syntax_more]
 >- metis_tac [syntax_prim]
 >- metis_tac [syntax_seq]
 >- metis_tac [syntax_yes,known_fixed]
 >- metis_tac [syntax_no,known_fixed]
 >- metis_tac [syntax_cond]
 >- metis_tac [syntax_call]
 >- metis_tac [syntax_empty]
 >- metis_tac [syntax_erase,known_fixed]
 >- metis_tac [syntax_keep] >>
 ‘¬staticD (shapeD p q)’ by simp [staticD_def,shapeD_def,quoteD_def] >>
 fs [realizes_def] >> res_tac >> gvs [] >> metis_tac [syntax_shape,fixed_var]
QED
Definition checked_table_def:
 checked_table src adr ix tab prog orig resid next pars body (out:(datum # datum list) list) ⇔
 ∀k h. MEM (k,h) out ⇒
 ∃i ps us e d.
   k = enc [Sym i;enc ps] ∧ LENGTH us = LENGTH ps ∧ (∃ws. LIST_REL holds ps ws) ∧
   MEM (rowD (Sym i) (paramsD us) (pack e)) prog ∧
   ALOOKUP orig (src (Sym i)) = SOME (us,e) ∧
   ALOOKUP resid (adr (ix k)) = SOME (prune ps us,d) ∧
   resolves tab k (ix k) ∧ relates tab d (body k h) ∧
   pars k h = paramsD (prune ps us) ∧
   parametersD (paramsD us) (enc ps) (paramsD (prune ps us)) ∧
   scan F (body k h) (next k h) ∧
   template ix (next k h) (ZIP (us,ps)) NONE e d
End
Theorem checked_syntax:
 checked_table src adr ix tab prog orig resid next pars body out ⇒
 syntax_table src adr ix tab prog orig resid next pars body out
Proof
 PURE_REWRITE_TAC [checked_table_def,syntax_table_def] >> rpt strip_tac >>
 first_x_assum (qspecl_then [‘k’,‘h’] mp_tac) >> simp [] >> strip_tac >>
 qexistsl_tac [‘i’,‘ps’,‘us’,‘prune ps us’,‘e’,‘d’] >>
 simp [] >> metis_tac [template_sound,realize_zip]
QED
Theorem checked_keys:
 generated prog s next pars body out ∧
 checked_table src adr ix tab prog orig resid next pars body out ⇒
 ∀n k. MEM k (MAP FST out) ⇒
 agrees src (λk. adr (ix k)) k
   (run (executable (λi. src (Sym i)) orig) n)
   (run (executable adr resid) n)
Proof metis_tac [checked_syntax,syntax_all_keys]
QED

Theorem reject_unlisted:
 ¬template ix [] ctx NONE (Named i args) (Edge j ys)
Proof simp [Once template_cases]
QED
Theorem reject_wrong_target:
 (∀k. MEM k deps ⇒ ix k ≠ j) ⇒
 ¬template ix deps ctx NONE (Named i args) (Edge j ys)
Proof simp [Once template_cases] >> metis_tac []
QED
Theorem reject_erased_perform:
 ¬template ix deps ctx (SOME (quoteD v::ps)) (More (Prim PerformK a) b) d
Proof
 simp [Once template_cases,quoteD_def,shapeD_def] >>
 ‘∀xs. operate PerformK xs ≠ ret v’ by
    (Cases >> simp [operate_def,fail_def,ret_def] >> Cases_on ‘t’ >>
     simp [operate_def,effect_def,ret_def,fail_def] >> Cases_on ‘t'’ >> simp [operate_def,fail_def]) >>
 simp [Once known_value_cases]
QED
Theorem checked_entry:
 generated prog s next pars body out ∧
 checked_table src adr ix tab prog orig resid next pars body out ⇒
 ∀n x cb. run (executable adr resid) n (adr (ix (rootKey s))) [x] cb =
           run (executable (λi. src (Sym i)) orig) n (src (Sym 2)) [s;x] cb
Proof metis_tac [checked_syntax,syntax_root]
QED
Theorem checked_heap:
 generated prog s next pars body out ∧
 checked_table src adr ix tab prog orig resid next pars body out ∧
 MEM (enc [name;enc ps]) (MAP FST out) ∧ LIST_REL holds ps vs ∧
 (∀n. normal n p i (LENGTH vs)
    (run (executable (λu. src (Sym u)) orig) n (src name))) ∧
 (∀n. normal n q j (LENGTH (prune ps vs))
    (run (executable adr resid) n (adr (ix (enc [name;enc ps]))))) ⇒
 ∀w obs. completes p i vs w obs ⇔ completes q j (prune ps vs) w obs
Proof
 strip_tac >> drule checked_syntax >> strip_tac >> drule derive_rows >>
 strip_tac >> drule every_key_heap >>
 disch_then (qspecl_then [‘vs’,‘src’,‘q’,‘ps’,‘p’,‘name’,‘j’,‘i’,‘λk. adr (ix k)’,‘executable adr resid’,‘executable (λi. src (Sym i)) orig’] mp_tac) >> simp []
QED
val _=export_theory();
