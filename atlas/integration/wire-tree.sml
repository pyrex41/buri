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

Theorem returnW:
 ∀i xs v. acalls i xs v ⇒ ∀u. (acalls i xs u ⇔ u = v)
Proof
 PURE_REWRITE_TAC [acalls_def,yields_def] >> rpt gen_tac >>
 disch_then (qx_choose_then ‘b’ assume_tac) >> gen_tac >> eq_tac
 >- (disch_then (qx_choose_then ‘c’ assume_tac) >>
     POP_ASSUM_LIST (map_every (fn th => mp_tac (Q.SPEC ‘b+c’ th))) >>
     simp [ret_def] >> metis_tac [])
 >> strip_tac >> gvs [] >> metis_tac []
QED

fun callW t =
 let val (h,args) = strip_comb t
     val (i,xs,u) = case args of [a,b,c] => (a,b,c) | _ => raise Match
     val _ = if same_const h “acalls” then () else raise Match
     val eq = driveconv NO_CONV “run onlineV3 ^fuel ^i ^xs unused”
     val v = rand (rhs (concl eq))
     val ok = prove(“acalls ^i ^xs ^v”,PURE_REWRITE_TAC [acalls_def] >>
       MATCH_MP_TAC clockF >> BETA_TAC >> gen_tac >> ACCEPT_TAC eq)
 in SPEC u (MATCH_MP returnW ok) end
 handle HOL_ERR e => (print (Feedback.exn_to_string (HOL_ERR e)); raise Fail "call") | Match => raise mk_HOL_ERR "Wire" "callW" "not a call";

fun tapeW dir name p s r d =
 let val raw = fileW (dir ^ "/program.tape")
     val w = decodedW “readW ^raw”
 in save_thm (name ^ "_tape",prove(
    “readW ^raw = SOME ^w ∧ sc_verify ^p ^s ^r ^d ^w”, computeLib.RESTR_EVAL_TAC [“acalls”,“yields”] >> CONV_TAC (TOP_DEPTH_CONV callW) >> simp [] >> EVAL_TAC)) end;
val aw = tapeW "artifact" "affine" “affineCoreW” “affineStaticW” “affineRowsW” “affineProofW”;
val tw = tapeW "tree" "tree" tp ts tr td;

Definition acceptedW_def:
 acceptedW src core ir pr tape ⇔
   ∃p s r d w. parsedW src core ir pr p s r d ∧ readW tape = SOME w ∧
     allocationWF p ∧ specOnline p s r d ∧ sc_verify p s r d w ∧
     ∀P. P.stack_limit=NONE ⇒
       ∃m b. sourceStore shenFile=SOME m ∧
       ∀fuel. b ≤ fuel ⇒
         runB P fuel <|ctl:=Eval (inputU p s r d w) invokeU;kont:=[];mem:=m|> =
           VDone [] (Normal (VBool T))
End

Theorem tape_sound:
 ∀src core ir pr p s r d tape w.
   parsedW src core ir pr p s r d ∧ allocationWF p ∧ specOnline p s r d ∧
   readW tape = SOME w ∧ sc_verify p s r d w ⇒ acceptedW src core ir pr tape
Proof
 rpt gen_tac >> strip_tac >> PURE_REWRITE_TAC [acceptedW_def] >>
 qexistsl_tac [‘p’,‘s’,‘r’,‘d’,‘w’] >> simp [] >> rpt strip_tac >>
 ‘specWF p’ by metis_tac [allocationWF_def] >>
 mp_tac (Q.SPECL [‘P’,‘p’,‘s’,‘r’,‘d’,‘w’] source_execution) >>
 impl_tac >- simp [] >> disch_then (qx_choosel_then [‘m’,‘b’] strip_assume_tac) >>
 qexistsl_tac [‘m’,‘b’] >> simp [GSYM NOT_LESS]
QED

fun acceptW name check =
 let fun get suffix = DB.fetch "-" (name ^ suffix)
     val parsed = get "_parse"
     val (lhs,rhs) = dest_eq (concl (CONJUNCT1 check))
     val args = snd (strip_comb (concl parsed)) @ [rand lhs,rand rhs]
 in save_thm ("accepted_" ^ name,
    MP (SPECL args tape_sound)
       (CONJ parsed (CONJ (get "_wf") (CONJ (get "_online") check)))) end;
val _ = acceptW "affine" aw;
val _ = acceptW "tree" tw;
