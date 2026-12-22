val [tsrc,tcore,tir,tpr] = filesW "tree";
fun decodedW tm = optionSyntax.dest_some (rhs (concl (EVAL tm)));
fun secondW tm = rand (rator (rand tm));
val tp = decodedW “readW ^tcore”;
val ts = secondW (decodedW “readW ^tsrc”);
val tr = secondW (decodedW “readW ^tir”);
val td = secondW (decodedW “proofW ^tpr”);
val _ = save_thm ("tree_parse",prove(
 “parsedW ^tsrc ^tcore ^tir ^tpr ^tp ^ts ^tr ^td”, EVAL_TAC));
val _ = save_thm ("tree_online",prove(
 “specOnline ^tp ^ts ^tr ^td”,
 simp [specOnline_def,acalls_def,rootKey_def,quoteD_def,enc_def] >>
 MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >>
 CONV_TAC (LAND_CONV (driveconv NO_CONV)) >> REFL_TAC));
val tbody = secondW (rand (secondW tp));
val tableW = “[(2:num,enc [Sym 1002;Sym 36],enc [Sym 5;Sym 1003;Sym 1002;Sym 36]);
               (1003,enc [Sym 1002;Sym 36],^tbody)]”;
val table_eq = prove(“^tp = tableI ^tableW”, EVAL_TAC);
val apply2W = prove(
 “∀ds vs i x y.
   (∃a. ALOOKUP ds i = SOME (enc [Sym 1002;Sym 36],a)) ∧
   scopedI ds vs x ∧ scopedI ds vs y ⇒
   scopedI ds vs (Cell (Sym 5) (Cell (Sym i) (enc [x;y])))”,
 rpt strip_tac >> irule scopedI_call >> reverse conj_tac >- (
 qexistsl_tac [‘a’,‘[1002;36]’] >> simp [ALOOKUP_def]) >> simp [] >> metis_tac []);
val structuralW = map (fn th=>irule (REWRITE_RULE [enc_def] th))
 [legalI_quote,legalI_test,legalI_call,legalI_lookup,legalI_empty,legalI_more,legalI_operator,
  checkedM_lit,checkedM_call,checkedM_var,checkedM_nil,checkedM_more,checkedM_op,
  scopedI_literal,scopedI_branch,apply2W,scopedI_unary,scopedI_binary,scopedI_variable];
val _ = save_thm ("tree_wf",prove(“allocationWF ^tp”,
 PURE_ONCE_REWRITE_TAC [table_eq] >>
 simp [allocationWF_def,decodeE,rowM_def,specWF_def,table_injE,wfTableI_def,ALOOKUP_def] >>
 rpt conj_tac >> TRY (rpt gen_tac >> disch_then (DISJ_CASES_THEN STRIP_ASSUME_TAC) >> gvs []) >> rpt conj_tac >> TRY (qexists_tac ‘[1002;36]’) >>
 simp [enc_def] >>
 rpt (FIRST ([conj_tac,CHANGED_TAC (simp [ALOOKUP_def])] @ structuralW))));

Definition verifiedWireW_def:
 verifiedWireW src core ir pr ⇔
   ∃p s r d. parsedW src core ir pr p s r d ∧ allocationWF p ∧ specOnline p s r d ∧
     ∀P. P.stack_limit=NONE ⇒ checkerAccepts P p s r d ∧
       ∀x. specObsEq (specRun p [s;x]) (specRun r [x])
End

Theorem wire_sound:
 ∀src core ir pr p s r d.
   parsedW src core ir pr p s r d ∧ allocationWF p ∧ specOnline p s r d ⇒
   verifiedWireW src core ir pr
Proof
 rpt gen_tac >> strip_tac >> rw [verifiedWireW_def] >>
 qexistsl_tac [‘p’,‘s’,‘r’,‘d’] >> metis_tac [online_correct]
QED

fun joinW name =
 let fun get suffix = DB.fetch "-" (name ^ suffix)
     val parsed = get "_parse"
     val args = snd (strip_comb (concl parsed))
 in save_thm ("verified_" ^ name,
    MP (SPECL args wire_sound)
       (CONJ parsed (CONJ (get "_wf") (get "_online")))) end;
val _ = app (ignore o joinW) ["affine","tree"];
