val selectB=Define ‘fetchB n p k h =
 Specialize$run onlineV3 n [F;F;F;T;T;F] [p;k;sc_path p k (enc h)] unused’;
val unpack=Define ‘(fieldsB ([],OK (Cell k rest))=splitJ rest) ∧
 (fieldsB _=(Nil,Nil,Nil))’;
val fV=Define ‘fieldsV x=FST (fieldsB x)’;
val fY=Define ‘fieldsY x=FST (SND (fieldsB x))’;
val fC=Define ‘fieldsC x=SND (SND (fieldsB x))’;
val invert=prove(
 “a=Specialize$ret (item k v y c) ⇒ fieldsV a=v ∧ fieldsY a=y ∧ fieldsC a=c”,
 rw [SpecializeTheory.ret_def,item_def,enc_def,fV,fY,fC,unpack,splitJ_def]);
val raws=Define ‘(rawB n p []=Nil) ∧
 (rawB n p ((k,h)::ws)=Cell (rowD k (fieldsV (fetchB n p k h)) (fieldsY (fetchB n p k h))) (rawB n p ws))’;
val certs=Define ‘(proofB n p []=Nil) ∧
 (proofB n p ((k,h)::ws)=Cell (fieldsC (fetchB n p k h)) (proofB n p ws))’;
val valid=Define ‘validB n p keys k h a ⇔
 sc_key p k ∧ sc_history p (enc h) ∧
 a=Specialize$ret (item k (fieldsV a) (fieldsY a) (fieldsC a)) ∧
 (case exec_edges n (fieldsY a) of ([],OK v) => sc_cover v keys | _ => F)’;
val rowsOK=Define ‘
 (okB n p root keys [] seen ⇔ seen) ∧
 (okB n p root keys ((k,h)::ws) seen ⇔
 validB n p keys k h (fetchB n p k h) ∧
 okB n p root keys ws (seen ∨ k=root ∧ enc h=Nil))’;
val rowShape=prove(
 “∀n p root keys r d w seen. exec_rows n p root keys r d w seen ⇒
 (w=Nil ∧ r=Nil ∧ d=Nil ∧ seen) ∨
 ∃k h ws v y rs c ds. w=Cell (Cell k (Cell h Nil)) ws ∧
 r=Cell (rowD k v y) rs ∧ d=Cell c ds”,
 ho_match_mp_tac exec_rows_ind >> simp [exec_rows_def,rowD_def] >> metis_tac []);
val rowsBridge=prove(
 “∀ws r d seen. exec_rows n p root keys r d (tasks ws) seen ⇔
 okB n p root keys ws seen ∧ r=rawB n p ws ∧ d=proofB n p ws”,
 Induct >- (rpt gen_tac >> simp [tasks_def,rowsOK,raws,certs] >> eq_tac >-
 (strip_tac >> drule rowShape >> simp [] >> metis_tac []) >>
 strip_tac >> gvs [exec_rows_def]) >>
 gen_tac >> PairCases_on ‘h’ >> rpt gen_tac >>
 simp [tasks_def,rowsOK,raws,certs,valid,item_def,enc_def] >>
 eq_tac >> strip_tac
 >- (drule rowShape >> simp [] >> strip_tac >>
 gvs [rowD_def,exec_rows_def,GSYM selectB] >>
 drule (REWRITE_RULE [item_def,enc_def] invert) >> simp []) >>
 gvs [rowD_def,exec_rows_def,GSYM selectB]);
val heads=prove(
 “∀ws. MAP shHead (argsK (tasks ws))=MAP FST ws”,
 Induct >> simp [tasks_def,argsK_def] >> gen_tac >> PairCases_on ‘h’ >>
 simp [tasks_def,argsK_def,shHead_def]);
