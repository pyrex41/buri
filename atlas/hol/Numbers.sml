open ActiveKeysTheory;
val [sm,ar,bi,un]=map path ["small","arithmetic","binary","unary"];
Definition tiny_def:
 tiny i ⇔ -1073741824i < i ∧ i < 1073741824
End
Theorem safe_times:
 tiny i ∧ tiny j ⇒ fits (i*j)
Proof
 simp [tiny_def,fits_def] >> strip_tac >>
 ‘∀x:int. 0 < x ⇒ x * -1073741824 ≤ x*j ∧ x*j ≤ x*1073741824’ by
 (rpt strip_tac >> simp [INT_LE_MONO] >> intLib.ARITH_TAC) >>
 Cases_on ‘0 < i’ >- (first_x_assum (qspec_then ‘i’ mp_tac) >> intLib.ARITH_TAC) >>
 Cases_on ‘i = 0’ >- simp [] >>
 first_x_assum (qspec_then ‘-i’ mp_tac) >> simp [INT_NEG_LMUL] >> intLib.ARITH_TAC
QED
Definition smallD_def:
 (smallD (Num i) ⇔ tiny i) ∧ (smallD _ ⇔ F)
End
Theorem small_run:
 wcalls ^sm [a] (truth (smallD a))
Proof
 Cases_on ‘a’ >> simp [smallD_def,tiny_def,truth_def] >> TRY (direct "small" >> NO_TAC) >>
 simp [wcalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute "small" >>
 Cases_on ‘i < 1073741824’ >> simp [lessD_def,truth_def,bind_ret,branch_def]
QED
Definition folded_def:
 folded xs y ⇔ y = xs ∨ ∃z. y = quoteD z
End
Theorem arith_ok:
 tiny i ∧ tiny j ⇒ ∃y. wcalls ^ar [opn;Num i;Num j;xs] y ∧ folded (Cell opn xs) y
Proof
 strip_tac >> ‘fits (i*j)’ by metis_tac [safe_times] >>
 ‘fits (i+j) ∧ fits (i-j)’ by (fs [tiny_def,fits_def] >> intLib.ARITH_TAC) >>
 simp [wcalls_def,yields_def] >>
 Cases_on ‘opn = Sym 16’ >> Cases_on ‘opn = Sym 29’ >> Cases_on ‘opn = Sym 62’ >> Cases_on ‘opn = Sym 63’ >> gvs [] >>
 simp [folded_def,quoteD_def] >>
 FIRST (map (fn q => qexists_tac q >> conj_tac >- (qexists_tac ‘1’ >> Cases >> execute "arithmetic" >>
   simp [quoteD_def,lessD_def,addD_def,subD_def,mulD_def,checked_def,bind_ret,truth_def] >> NO_TAC) >> simp [quoteD_def])
 [‘quoteD (truth (i<j))’,‘quoteD (Num (i+j))’,‘quoteD (Num (i-j))’,‘quoteD (Num (i*j))’,‘Cell opn xs’])
QED


