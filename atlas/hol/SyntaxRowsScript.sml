open HolKernel Parse boolLib bossLib listTheory alistTheory
 SpecializeTheory MachineTheory LinkTheory CoreReadTheory RawTheory KeysTheory
 SearchTheory KeySoundTheory AllKeysTheory;
val _=new_theory "SyntaxRows";

(* The syntax is Machine.expr, shared with the loader and linked IR.
   One layer evaluates relative to the oracle for recursive calls. *)
Definition values_def:
 (values (Cell a b) = a :: values b) ∧ (values _ = [])
End
Theorem values_enc[simp]:
 ∀vs. values (enc vs) = vs
Proof Induct >> simp [enc_def,values_def]
QED
Definition operate_def:
 (operate HdK [x] = headD x) ∧ (operate TlK [x] = tailD x) ∧
 (operate NumK [x] = numberD x) ∧ (operate PairK [x] = pairD x) ∧
 (operate RaiseK [x] = fail x) ∧ (operate PerformK [x] = effect x) ∧
 (operate ConsK [x;y] = ret (Cell x y)) ∧ (operate EqK [x;y] = equalD x y) ∧
 (operate AddK [x;y] = addD x y) ∧ (operate SubK [x;y] = subD x y) ∧
 (operate MulK [x;y] = mulD x y) ∧ (operate LtK [x;y] = lessD x y) ∧
 (operate _ _ = fail Nil)
End
Definition meaning_def:
 (meaning addr (f:oracle) cb env (Var x) =
   case ALOOKUP env x of SOME v => ret v | NONE => fail Nil) ∧
 (meaning addr f cb env (Quoted v) = ret v) ∧
 (meaning addr f cb env (Lit v) = ret v) ∧
 (meaning addr f cb env (View e) = meaning addr f cb env e) ∧
 (meaning addr f cb env (More a b) =
   bind (meaning addr f cb env a) (λx.
     bind (meaning addr f cb env b) (λxs. ret (Cell x xs)))) ∧
 (meaning addr f cb env (IfK c a b) =
   bind (meaning addr f cb env c) (λx. branch x
       (meaning addr f cb env a) (meaning addr f cb env b))) ∧
 (meaning addr f cb env (SeqK a b) =
   bind (meaning addr f cb env a) (λx. meaning addr f cb env b)) ∧
 (meaning addr f cb env (Prim p es) =
   bind (meaning addr f cb env es) (λxs. operate p (values xs))) ∧
 (meaning addr f cb env (Named i es) =
   bind (meaning addr f cb env es) (λxs. f (addr i) (values xs) cb)) ∧
 (meaning addr f cb env (Edge i es) =
   bind (meaning addr f cb env es) (λxs. f (addr i) (values xs) cb)) ∧
 (meaning addr f cb env _ = fail Nil)
End
(* Syntactic, pure constants only. A folded primitive must return a value
   with no events. Checked overflow, RaiseK and PerformK cannot be erased. *)
Inductive fixed:
[~var:] ALOOKUP env idnum = SOME v ⇒ fixed env (Var idnum) v
[~quote:] fixed env (Quoted v) v
[~nil:] fixed env (Lit Nil) Nil
[~more:] fixed env a x ∧ fixed env b xs ⇒ fixed env (More a b) (Cell x xs)
[~prim:] fixed env es xs ∧ operate p (values xs) = ret v ⇒ fixed env (Prim p es) v
End
Theorem fixed_sound:
 ∀env e v. fixed env e v ⇒ ∀addr f cb. meaning addr f cb env e = ret v
Proof gen_tac >> ho_match_mp_tac fixed_ind >> simp [meaning_def,bind_ret]
QED
Inductive syntax:
[~constant:] fixed l e v ∧ fixed r d v ⇒ syntax dst deps l r NONE e d
[~view:] syntax dst deps l r NONE e d ⇒ syntax dst deps l r NONE e (View d)
[~more:] syntax dst deps l r NONE a x ∧ syntax dst deps l r NONE b y ⇒
 syntax dst deps l r NONE (More a b) (More x y)
[~prim:] syntax dst deps l r NONE a x ⇒
 syntax dst deps l r NONE (Prim p a) (Prim p x)
[~seq:] syntax dst deps l r NONE a x ∧ syntax dst deps l r NONE b y ⇒
 syntax dst deps l r NONE (SeqK a b) (SeqK x y)
[~yes:] fixed l c (Sym 1) ∧ syntax dst deps l r NONE a x ⇒
 syntax dst deps l r NONE (IfK c a b) x
[~no:] fixed l c (Sym 0) ∧ syntax dst deps l r NONE b y ⇒
 syntax dst deps l r NONE (IfK c a b) y
[~cond:] syntax dst deps l r NONE c z ∧ syntax dst deps l r NONE a x ∧
 syntax dst deps l r NONE b y ⇒
 syntax dst deps l r NONE (IfK c a b) (IfK z x y)
[~call:] MEM (enc [Sym i;enc ps]) deps ∧ dst (enc [Sym i;enc ps]) = j ∧
 syntax dst deps l r (SOME ps) a x ⇒
 syntax dst deps l r NONE (Named i a) (Edge j x)
[~empty:] syntax dst deps l r (SOME []) (Lit Nil) (Lit Nil)
[~erase:] fixed l a v ∧ syntax dst deps l r (SOME ps) b y ⇒
 syntax dst deps l r (SOME (quoteD v::ps)) (More a b) y
[~keep:] syntax dst deps l r NONE a x ∧ syntax dst deps l r (SOME ps) b y ⇒
 syntax dst deps l r (SOME (Sym 9::ps)) (More a b) (More x y)
[~shape:] fixed l a v ∧ fixed r x v ∧ holds (shapeD pat q) v ∧
 syntax dst deps l r (SOME ps) b y ⇒
 syntax dst deps l r (SOME (shapeD pat q::ps)) (More a b) (More x y)
End

Definition proves_def:
 (proves src dst deps NONE a b ⇔ deriv src dst deps a b) ∧
 (proves src dst deps (SOME ps) a b ⇔
   ∀c d. (∀vs. LIST_REL holds ps vs ⇒
     deriv src dst deps (λf. c f (enc vs)) (λg. d g (enc (prune ps vs)))) ⇒
     deriv src dst deps (λf. bind (a f) (c f)) (λg. bind (b g) (d g)))
End
Theorem syntax_sound:
 ∀ix deps l r mode a b. syntax ix deps l r mode a b ⇒
 proves src (λk. adr (ix k)) deps mode
  (λf. meaning (λi. src (Sym i)) f cb l a)
  (λg. meaning adr g cb r b)
Proof
 ntac 4 gen_tac >> ho_match_mp_tac syntax_ind >> simp [proves_def] >> rpt strip_tac >> imp_res_tac fixed_sound >> simp [meaning_def,bind_ret,deriv_same,branch_def] >>
 TRY (ho_match_mp_tac deriv_seq >> simp [deriv_same] >>
      gen_tac >> ho_match_mp_tac deriv_seq >> simp [deriv_same] >> NO_TAC) >>
 TRY (ho_match_mp_tac deriv_seq >> simp [deriv_same] >> gen_tac >>
   Cases_on ‘x = Sym 1’ >> simp [] >> Cases_on ‘x = Sym 0’ >> simp [deriv_same] >> NO_TAC)
 >- (first_x_assum ho_match_mp_tac >> simp [] >> rpt strip_tac >>
     irule (BETA_RULE (Q.SPECL [‘src’,‘λk. adr (ix k)’,‘deps’] deriv_edge)) >> simp [])
 >- fs [enc_def,prune_def] >>
 simp [bind_assoc,bind_ret] >>
 TRY (ho_match_mp_tac deriv_seq >> simp [] >> gen_tac) >>
 first_x_assum ho_match_mp_tac >> rpt strip_tac
 >- (qpat_x_assum ‘∀vs. _ ⇒ deriv _ _ _ _ _’ (qspec_then ‘v::vs’ mp_tac) >>
     simp [holds_literal,enc_def,prune_def,staticD_def] >> simp [quoteD_def])
 >- (qpat_x_assum ‘∀vs. _ ⇒ deriv _ _ _ _ _’ (qspec_then ‘x::vs’ mp_tac) >>
     simp [holds_any,enc_def,prune_def,staticD_def,quoteD_def]) >>
 qpat_x_assum ‘∀vs. _ ⇒ deriv _ _ _ _ _’ (qspec_then ‘v::vs’ mp_tac) >>
 simp [enc_def,prune_def,staticD_def] >> simp [quoteD_def,shapeD_def,enc_def]
QED

(* Keys, addresses, parameter lists, call dependencies and both bodies
   are checked against the row emitted by the driver. No oracle, execution
   result, or semantic equivalence occurs in this predicate. *)
Definition syntax_table_def:
 syntax_table src adr ix tab prog orig resid next pars body out ⇔
 ∀k h. MEM (k,h) out ⇒
 ∃i ps us ts e d.
   k = enc [Sym i;enc ps] ∧ (∃ws. LIST_REL holds ps ws) ∧
   MEM (rowD (Sym i) (paramsD us) (pack e)) prog ∧
   ALOOKUP orig (src (Sym i)) = SOME (us,e) ∧
   ALOOKUP resid (adr (ix k)) = SOME (ts,d) ∧
   resolves tab k (ix k) ∧ relates tab d (body k h) ∧
   pars k h = paramsD ts ∧ parametersD (paramsD us) (enc ps) (paramsD ts) ∧
   scan F (body k h) (next k h) ∧
   ∀vs. LIST_REL holds ps vs ⇒
    syntax ix (next k h) (ZIP (us,vs)) (ZIP (ts,prune ps vs)) NONE e d
End
Definition executable_def:
 executable addr table (f:oracle) path vs cb =
 case ALOOKUP table path of
   NONE => fail Nil
 | SOME (us,e) => meaning addr f cb (ZIP (us,vs)) e
End
Theorem derive_rows:
 syntax_table src adr ix tab prog orig resid next pars body out ⇒
 rows (executable (λi. src (Sym i)) orig) (executable adr resid)
       src (λk. adr (ix k)) next out
Proof
 PURE_REWRITE_TAC [syntax_table_def,rows_def] >> strip_tac >> rpt gen_tac >>
 strip_tac >> first_x_assum (qspecl_then [‘k’,‘h’] mp_tac) >>
 impl_tac >- simp [] >> strip_tac >> gvs [] >>
 simp [executable_def] >> first_x_assum (qspec_then ‘vs’ mp_tac) >>
 simp [] >> strip_tac >> drule syntax_sound >> simp [proves_def]
QED
Theorem syntax_all_keys:
 generated prog s next pars body out ∧
 syntax_table src adr ix tab prog orig resid next pars body out ⇒
 ∀n k. MEM k (MAP FST out) ⇒
 agrees src (λk. adr (ix k)) k
   (run (executable (λi. src (Sym i)) orig) n)
   (run (executable adr resid) n)
Proof metis_tac [derive_rows,all_keys]
QED
Theorem syntax_root:
 generated prog s next pars body out ∧
 syntax_table src adr ix tab prog orig resid next pars body out ⇒
 ∀n x cb. run (executable adr resid) n (adr (ix (rootKey s))) [x] cb =
           run (executable (λi. src (Sym i)) orig) n (src (Sym 2)) [s;x] cb
Proof strip_tac >> drule derive_rows >> strip_tac >> drule_all root_agreement >> simp []
QED
val _=export_theory();
