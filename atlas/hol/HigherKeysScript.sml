open HolKernel Parse boolLib bossLib listTheory alistTheory SpecializeTheory MachineTheory
 LinkTheory CoreReadTheory RawTheory KeysTheory SearchTheory KeySoundTheory
 SymbolicRowsTheory HeapTheory ClosureRowsTheory;
val _=new_theory "HigherKeys";

(* Split the key once. A dynamic field introduces a fresh HOL variable,
   including arbitrary procedure handles, never a sample test value. *)
Inductive fields:
[~empty:] P ([]:datum list) ([]:datum list) ⇒ fields [] P
[~fixed:] fields ps (λxs ys. P (x::xs) ys) ⇒ fields (quoteD x::ps) P
[~live:] ¬staticD pat ∧ (∀x. fields ps (λxs ys. P (x::xs) (x::ys))) ⇒
  fields (pat::ps) P
End

Theorem fields_sound:
 ∀ps P. fields ps P ⇒ ∀vs. LIST_REL holds ps vs ⇒ P vs (prune ps vs)
Proof
 ho_match_mp_tac fields_ind >> simp [prune_def] >> rpt strip_tac >>
 gvs [prune_def] >> metis_tac [literal_value,staticD_def]
QED

Definition schema_def:
 schema p q N i j ps ⇔
 ∃us ts a b. ALOOKUP p i = SOME (us,a) ∧ ALOOKUP q j = SOME (ts,b) ∧
 fields ps (λxs ys. LENGTH us = LENGTH xs ∧ LENGTH ts = LENGTH ys ∧
    shape p q N (ZIP(us,xs)) a (ZIP(ts,ys)) b)
End

Theorem schema_sound:
 covered p q N ∧ schema p q N i j ps ∧ LIST_REL holds ps vs ⇒
 ∀n w t. worlds (shape p q N) w t ⇒
 agrees (shape p q N) (entryK p i vs n w) (entryK q j (prune ps vs) n t)
Proof
 simp [schema_def] >> rpt strip_tac >> drule fields_sound >>
 disch_then (qspec_then ‘vs’ mp_tac) >> simp [] >> strip_tac >>
 simp [entryK_def] >> metis_tac [symbolic_row,sim_def]
QED

Definition higher_table_def:
 higher_table p ir tab ix N prog pars body out ⇔
 covered p (decodeK ir) N ∧
 ∀k h. MEM (k,h) out ⇒
 ∃i ps us a d. k = enc [Sym i;enc ps] ∧ LENGTH us = LENGTH ps ∧
  ALOOKUP p i = SOME (us,a) ∧ MEM (rowD (Sym i) (paramsD us) (pack a)) prog ∧
  resolves tab k (ix k) ∧ ALOOKUP ir (ix k) = SOME (prune ps us,d) ∧
  relates tab d (body k h) ∧ pars k h = paramsD (prune ps us) ∧
  schema p (decodeK ir) N i (ix k) ps
End

Theorem higher_generated:
 generated prog s next pars body out ∧
 higher_table p ir tab ix N prog pars body out ∧
 MEM (enc [Sym i;enc ps]) (MAP FST out) ∧ LIST_REL holds ps vs ⇒
 ∀n w t. worlds (shape p (decodeK ir) N) w t ⇒
 agrees (shape p (decodeK ir) N) (entryK p i vs n w)
   (entryK (decodeK ir) (ix (enc [Sym i;enc ps])) (prune ps vs) n t)
Proof
 simp [higher_table_def,MEM_MAP,pairTheory.EXISTS_PROD] >> rpt strip_tac >>
 first_x_assum drule >> strip_tac >> gvs [] >> metis_tac [schema_sound]
QED


Theorem higher_root:
 generated prog s next pars body out ∧
 higher_table p ir tab ix N prog pars body out ⇒
 ∀x n. agrees (shape p (decodeK ir) N)
   (entryK p 2 [s;x] n initial)
   (entryK (decodeK ir) (ix (rootKey s)) [x] n initial)
Proof
 strip_tac >> rpt gen_tac >>
 ‘MEM (rootKey s) (MAP FST out)’ by fs [generated_def] >>
 ‘rootKey s = enc [Sym 2;enc [quoteD s;Sym 9]]’ by
   simp [rootKey_def,enc_def,quoteD_def] >>
 ‘LIST_REL holds [quoteD s;Sym 9] [s;x]’ by simp [holds_literal,holds_any] >>
 ‘prune [quoteD s;Sym 9] [s;x] = [x]’ by
   (simp [prune_def,staticD_def] >> simp [quoteD_def]) >>
 metis_tac [higher_generated,initial_related]
QED
Theorem higher_clients:
 generated prog s next pars body out ∧
 higher_table p ir tab ix N prog pars body out ⇒
 ∀x n ks. FST (interact p ks [] (entryK p 2 [s;x] n initial)) =
 FST (interact (decodeK ir) ks [] (entryK (decodeK ir) (ix (rootKey s)) [x] n initial))
Proof
 strip_tac >> drule_all higher_root >> strip_tac >>
 ‘sealed p (decodeK ir) (shape p (decodeK ir) N)’ by
   metis_tac [higher_table_def,shape_sealed] >>
 metis_tac [client_sim]
QED
val _=export_theory();
