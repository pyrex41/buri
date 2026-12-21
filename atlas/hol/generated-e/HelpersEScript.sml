open HolKernel Parse boolLib bossLib DirectCertTheory AutoEscapeTheory DynDriveTheory CoreReadTheory LinkTheory WorkProofTheory IssuedTheory ProducingTheory AllocationDataTheory ActiveKeysTheory ActiveSearchTheory AllocationKeysTheory; val _=new_theory "HelpersE";
open HolKernel Parse boolLib bossLib SpecializeTheory GenerateTheory;
val _ = computeLib.upd_compset intReduce.add_int_compset;
fun decomp t = let val (h,args)=strip_comb t in (fst(dest_const h),args) end;
fun lines f =
 let val inp=TextIO.openIn f
     fun loop acc = case TextIO.inputLine inp of NONE => rev acc | SOME s=>loop(s::acc)
 in loop [] before TextIO.closeIn inp end;
open HolKernel Parse boolLib bossLib listTheory integerTheory SpecializeTheory
 MachineTheory ClockTheory InlineTheory GenerateTheory AtlasReplayTheory BridgeTheory;
fun MP th a=Thm.MP th a handle ex=>(Globals.max_print_depth:=12;print_thm th; print "\n"; print_thm a;raise ex);
val n = “clock:num”;
val outvar = “v:datum”;
val xvar = “x:datum”;
val yvar = “y:datum”;
val prog = “onlineV3”;
val data = fn xs=>listSyntax.mk_list(xs,“:datum”);
val elts = fst o listSyntax.dest_list;
val valof = rand o concl;
fun pathInfo s = case String.tokens Char.isSpace s of
   [label,path,arity] => (label,Parse.typedTerm [QUOTE path] “:bool list”,valOf(Int.fromString arity))
 | _ => raise Fail "malformed path";
val paths = map pathInfo (lines "apaths");
val forks = [prove(“forkD l r f (T::bs) = r f bs”,simp [forkD_def]),prove(“forkD l r f (F::bs) = l f bs”,simp [forkD_def])];
fun lookup def t =
  let val (_,args) = strip_comb t
      val th = foldl (fn (a,th) => AP_THM th a) def args
      fun reduce t = if is_comb t andalso is_abs(rator t) then BETA_CONV t
                     else (FIRST_CONV (map REWR_CONV forks) ORELSEC RATOR_CONV reduce) t
  in CONV_RULE (RAND_CONV (REPEATC reduce)) th end;
fun normal t =
 let val step = PURE_REWRITE_CONV [bind_assoc,bind_ret,HD,TL] THENC DEPTH_CONV BETA_CONV
 in QCONV (REPEATC (CHANGED_CONV step)) t end;
fun under t = mk_abs(n,t);
fun unfoldEq (label,ix,ar) =
 let val xs=List.tabulate(ar,fn i=>mk_var("arg"^Int.toString i,“:datum”))
     val av=data xs
     val c=“run ^prog (SUC ^n) ^ix ^av unused”
     val eq=PURE_REWRITE_CONV [CONJUNCT2 run_def] c
     val th=CONV_RULE (RAND_CONV normal) (TRANS eq (lookup onlineV3_def (rhs(concl eq))))
     val body=rhs(concl th)
 in (label,ix,xs,body,th) end;
open RawTheory MeasureTheory arithmeticTheory;
val rules=map unfoldEq paths;
fun entry name=valOf(List.find(fn (s,_,_,_,_)=>s=name) rules);
fun path label= #2(entry label);
fun eqn label= #5(entry label);
val [sp,mg,cp,ge,ac,ag,ins,mt,wh,em,wt,gr,ga,dec,wi,fo,act,kn,en] =
 map path ["split","msg","couple","generalize","accept","agree","instance","matches","whistle","embed","weight","growing","embeds","decide","widen","fold","actuals","known","enter"];
val sim=[headD_def,tailD_def,pairD_def,numberD_def,bind_ret,equalD_def,truth_def,branch_def,enc_def];
fun execute name=simp(eqn name::sim);
fun direct name=simp [acalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute name;
fun step name num =
 let val vs=List.tabulate(num,fn j=>mk_var("b"^String.implode(List.tabulate(j,fn _=> #"'")),“:num”))
     val bound=foldl (fn (x,t)=>“^x + ^t”) “0:num” vs
     val le=list_mk_conj(map(fn x=>“^x ≤ (fuel:num)”) vs)
 in simp [acalls_def,yields_def] >> strip_tac >> EXISTS_TAC “SUC ^bound” >>
    Cases >- simp [] >> rename1 ‘_ ≤ SUC fuel’ >> execute name >> strip_tac >> (SUBGOAL_THEN le STRIP_ASSUME_TAC >- decide_tac) >> simp sim end;
val [wk,psh,sn,rm,sl,cl,st,mn,hl,ent,fl,ac,kn] =
 map path ["work","push","seen","room","select","collect","start","main","holes","enter","fold","actuals","known"];
val joinImp = prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
val [pa,dr] = map path ["params","drive"];
val ga = path "gather";
val [sh,mat,pr,proj,un,bi,sm,ar]=map path ["shapeof","material","primitive","project","unary","binary","small","arithmetic"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Definition scanned_def:
 scanned m okey e ⇔ ∃ks. scan m e ks ∧ EVERY okey ks
End
Theorem scan_list:
 ∀xs. EVERY (scanned F okey) xs ⇒ scanned T okey (enc xs)
Proof
 Induct >> simp [scanned_def,enc_def] >> rpt strip_tac >> fs [scanned_def] >> metis_tac [scan_nil,scan_cons,EVERY_APPEND,EVERY_DEF]
QED
Theorem scan_op:
 t ≠ Sym 8 ∧ t ≠ Sym 38 ∧ t ≠ Sym 39 ∧ EVERY (scanned F okey) xs ⇒
 scanned F okey (Cell t (enc xs))
Proof
 strip_tac >> drule scan_list >> simp [scanned_def] >> metis_tac [scan_compound]
QED
Definition plain_def:
 plain x ⇔ (∃i. x = Sym i) ∨ (∃tag xs. x = Cell tag xs ∧ tag ≠ Sym 8 ∧ tag ≠ Sym 38)
End
Definition vw_def:
 vw a b z = enc [Sym 38;shapeD a b;z]
End
Definition tidy_def:
 tidy okey x ⇔ scanned F okey x ∧
 (∃p v. acalls ^sh [x] p ∧ holds p v) ∧
 (plain x ∨ (∃v. x = quoteD v) ∨ (∃a b z u v. x = vw a b z ∧ holds a u ∧ holds b v ∧ scanned F okey z))
End
Theorem tidy_sym:
 tidy okey (Sym i)
Proof
 simp [tidy_def,plain_def,scanned_def] >> conj_tac
 >- metis_tac [scan_atom,EVERY_DEF] >>
 qexistsl_tac [‘Sym 9’,‘Nil’] >> simp [holds_any] >> direct "shapeof"
QED
Theorem tidy_quote:
 tidy okey (quoteD v)
Proof
 simp [tidy_def,scanned_def] >> conj_tac
 >- (simp [quoteD_def] >> metis_tac [scan_quote,EVERY_DEF]) >>
 reverse conj_tac >- metis_tac [] >> qexistsl_tac [‘quoteD v’,‘v’] >> conj_tac >- (simp [quoteD_def] >> direct "shapeof") >> simp [holds_literal]
QED
Theorem tidy_other:
 t ≠ Sym 8 ∧ t ≠ Sym 38 ∧ t ≠ Sym 7 ∧ scanned F okey (Cell t xs) ⇒ tidy okey (Cell t xs)
Proof
 simp [tidy_def,plain_def] >> rpt strip_tac >> qexistsl_tac [‘Sym 9’,‘Nil’] >>
 simp [holds_any] >> direct "shapeof"
QED
Theorem tidy_view:
 holds a u ∧ holds b v ∧ scanned F okey z ⇒ tidy okey (vw a b z)
Proof
 strip_tac >> simp [tidy_def] >> rpt conj_tac
 >- (fs [scanned_def,vw_def,enc_def] >> metis_tac [scan_view])
 >- (qexistsl_tac [‘shapeD a b’,‘Cell u v’] >> simp [holds_pair,vw_def] >> direct "shapeof")
 >> metis_tac []
QED
Theorem tidy_parts:
 tidy okey x ⇒ scanned F okey x ∧ ∃p v. acalls ^sh [x] p ∧ holds p v
Proof simp [tidy_def]
QED
Theorem tidy_cons:
 tidy okey x ∧ tidy okey y ⇒ tidy okey (enc [Sym 7;x;y])
Proof
 disch_then (mp_tac o MATCH_MP (prove(“tidy okey x ∧ tidy okey y ⇒
 scanned F okey x ∧ scanned F okey y ∧ ∃a pat u v.
 acalls ^sh [x] a ∧ acalls ^sh [y] pat ∧ holds a u ∧ holds pat v”,metis_tac [tidy_parts]))) >>
 strip_tac >> PURE_ONCE_REWRITE_TAC [tidy_def] >> rpt conj_tac
 >- (mp_tac (Q.INST [‘t’|->‘Sym 7’,‘xs’|->‘[x;y]’,‘okey’|->‘okey’] scan_op) >> simp [enc_def])
 >- (qexistsl_tac [‘shapeD a pat’,‘Cell u v’] >> simp [holds_pair] >>
     qpat_x_assum ‘acalls _ [y] _’ mp_tac >> qpat_x_assum ‘acalls _ [x] _’ mp_tac >>
     simp [shapeD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "shapeof" 2)
 >> simp [enc_def,plain_def]
QED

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
 acalls ^sm [a] (truth (smallD a))
Proof
 Cases_on ‘a’ >> simp [smallD_def,tiny_def,truth_def] >> TRY (direct "small" >> NO_TAC) >>
 simp [acalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute "small" >>
 Cases_on ‘i < 1073741824’ >> simp [lessD_def,truth_def,bind_ret,branch_def]
QED
Definition folded_def:
 folded xs y ⇔ y = xs ∨ ∃z. y = quoteD z
End
Theorem arith_ok:
 tiny i ∧ tiny j ⇒ ∃y. acalls ^ar [opn;Num i;Num j;xs] y ∧ folded (Cell opn xs) y
Proof
 strip_tac >> ‘fits (i*j)’ by metis_tac [safe_times] >>
 ‘fits (i+j) ∧ fits (i-j)’ by (fs [tiny_def,fits_def] >> intLib.ARITH_TAC) >>
 simp [acalls_def,yields_def] >>
 Cases_on ‘opn = Sym 16’ >> Cases_on ‘opn = Sym 29’ >> Cases_on ‘opn = Sym 62’ >> Cases_on ‘opn = Sym 63’ >> gvs [] >>
 simp [folded_def,quoteD_def] >>
 FIRST (map (fn q => qexists_tac q >> conj_tac >- (qexists_tac ‘1’ >> Cases >> execute "arithmetic" >>
   simp [quoteD_def,lessD_def,addD_def,subD_def,mulD_def,checked_def,bind_ret,truth_def] >> NO_TAC) >> simp [quoteD_def])
 [‘quoteD (truth (i<j))’,‘quoteD (Num (i+j))’,‘quoteD (Num (i-j))’,‘quoteD (Num (i*j))’,‘Cell opn xs’])
QED


val [sm,ar,bi,un]=map path ["small","arithmetic","binary","unary"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem binary_ok:
 ∃y. acalls ^bi [opn;a;z;xs] y ∧ folded (Cell opn xs) y
Proof
 Cases_on ‘opn = Sym 7’
 >- (qexists_tac ‘quoteD (Cell a z)’ >> simp [folded_def,quoteD_def] >> direct "binary") >>
 Cases_on ‘opn = Sym 17’
 >- (qexists_tac ‘quoteD (truth (a=z))’ >> simp [folded_def,quoteD_def,truth_def] >> direct "binary") >>
 Cases_on ‘smallD a’
 >- (Cases_on ‘smallD z’
     >- (‘∃i j. a = Num i ∧ z = Num j ∧ tiny i ∧ tiny j’ by
         (Cases_on ‘a’ >> Cases_on ‘z’ >> fs [smallD_def]) >>
         gvs [] >>
         mp_tac (Q.INST [‘opn’|->‘opn’,‘xs’|->‘xs’,‘i’|->‘i’,‘j’|->‘j’] arith_ok) >>
         simp [] >> strip_tac >> qexists_tac ‘y’ >> simp [] >>
         ‘acalls ^sm [Num i] (Sym 1) ∧ acalls ^sm [Num j] (Sym 1)’ by
           (mp_tac (Q.INST [‘a’|->‘Num i’] small_run) >> mp_tac (Q.INST [‘a’|->‘Num j’] small_run) >> simp [truth_def]) >>
         qpat_x_assum ‘acalls ^sm [Num i] _’ mp_tac >> qpat_x_assum ‘acalls ^sm [Num j] _’ mp_tac >> qpat_x_assum ‘acalls ^ar _ _’ mp_tac >>
         MATCH_MP_TAC joinImp >> MATCH_MP_TAC joinImp >> step "binary" 3) >>
     qexists_tac ‘Cell opn xs’ >> simp [folded_def] >>
     mp_tac (Q.INST [‘a’|->‘z’] small_run) >> mp_tac small_run >>
     simp [truth_def] >> MATCH_MP_TAC joinImp >> step "binary" 2) >>
 qexists_tac ‘Cell opn xs’ >> simp [folded_def] >> mp_tac small_run >> simp [truth_def] >> step "binary" 1
QED
Theorem unary_ok:
 ∃y. acalls ^un [opn;a;xs] y ∧ folded (Cell opn xs) y
Proof
 Cases_on ‘opn = Sym 23’
 >- (qexists_tac ‘Cell opn xs’ >> simp [folded_def] >> direct "unary") >>
 Cases_on ‘opn = Sym 58’
 >- (Cases_on ‘a’ >> FIRST (map (fn q=> qexists_tac q >> simp [folded_def,quoteD_def] >>
      direct "unary" >> NO_TAC) [‘quoteD (Sym 0)’,‘quoteD (Sym 1)’])) >>
 Cases_on ‘opn = Sym 37’
 >- (Cases_on ‘a’ >> FIRST (map (fn q=> qexists_tac q >> simp [folded_def,quoteD_def] >>
      direct "unary" >> NO_TAC) [‘quoteD (Sym 0)’,‘quoteD (Sym 1)’])) >>
 Cases_on ‘a’ >> TRY (qexists_tac ‘Cell opn xs’ >> simp [folded_def] >> direct "unary" >> NO_TAC) >>
 rename1 ‘Cell l r’ >> qexists_tac ‘quoteD (if opn = Sym 19 then l else r)’ >>
 Cases_on ‘opn = Sym 19’ >> simp [folded_def,quoteD_def] >> direct "unary"
QED


val [mt0,pj,prim]=map path ["material","project","primitive"];
Theorem material_total:
 holds pat u ∧ tidy okey base ⇒ ∃y. acalls ^mt0 [pat;base] y ∧ tidy okey y
Proof
 PURE_ONCE_REWRITE_TAC [holds_cases] >> strip_tac >> gvs []
 >- (qexists_tac ‘base’ >> simp [] >> direct "material")
 >- (qexists_tac ‘quoteD u’ >> simp [tidy_quote,quoteD_def] >> direct "material")
 >> qexists_tac ‘vw p q base’ >> conj_tac
 >- (simp [vw_def,shapeD_def] >> direct "material")
 >> metis_tac [tidy_view,tidy_parts]
QED
Theorem ordinary:
 opn ≠ Sym 8 ∧ opn ≠ Sym 38 ∧ opn ≠ Sym 39 ∧ opn ≠ Sym 7 ∧ EVERY (tidy okey) xs ⇒
 tidy okey (Cell opn (enc xs))
Proof
 strip_tac >> irule tidy_other >> simp [] >> irule scan_op >> fs [EVERY_MEM] >> metis_tac [tidy_parts]
QED
Theorem project_total:
 holds a u ∧ holds pat v ∧ scanned F okey z ∧ tidy okey (Cell opn xs) ⇒
 ∃y. acalls ^pj [opn;vw a pat z;xs] y ∧ tidy okey y
Proof
 strip_tac >> Cases_on ‘opn = Sym 37’
 >- (qexists_tac ‘quoteD (Sym 1)’ >> simp [tidy_quote,quoteD_def] >> direct "project") >>
 ‘tidy okey (enc [Sym 19;z]) ∧ tidy okey (enc [Sym 20;z])’ by
 (conj_tac >> PURE_ONCE_REWRITE_TAC [CONJUNCT2 enc_def] >> irule tidy_other >> simp [] >> irule scan_op >> simp []) >>
 Cases_on ‘opn = Sym 19’
 >- (‘∃y. acalls ^mt0 [a;enc [Sym 19;z]] y ∧ tidy okey y’ by metis_tac [material_total] >>
    qexists_tac ‘y’ >> simp [] >> qpat_x_assum ‘acalls _ _ _’ mp_tac >>
    simp [vw_def,shapeD_def,enc_def] >> step "project" 1) >>
 Cases_on ‘opn = Sym 20’
 >- (‘∃y. acalls ^mt0 [pat;enc [Sym 20;z]] y ∧ tidy okey y’ by metis_tac [material_total] >>
    qexists_tac ‘y’ >> simp [] >> qpat_x_assum ‘acalls _ _ _’ mp_tac >>
    simp [vw_def,shapeD_def,enc_def] >> step "project" 1) >>
 qexists_tac ‘Cell opn xs’ >> simp [vw_def,shapeD_def,enc_def] >> direct "project"
QED
val hl=path "holes" and ent=path "enter" and sh=path "shapeof";
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem active_holes_run:
 ∀xs. acalls ^hl [enc xs] (blanks (LENGTH xs))
Proof
 Induct >- (simp [blanks_def,enc_def] >> direct "holes") >>
 gen_tac >> pop_assum mp_tac >> simp [blanks_def,enc_def] >> step "holes" 1
QED
Theorem active_actuals_run:
 ∀xs. acalls ^act [enc xs;blanks (LENGTH xs)] (enc xs)
Proof
 ‘acalls ^kn [Sym 9] (Sym 0)’ by
 (simp [acalls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> simp (pairD_def :: eqn "known" :: sim)) >>
 Induct >- (simp [blanks_def,enc_def] >> direct "actuals") >>
 gen_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
 simp [blanks_def,enc_def,GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "actuals" 2
QED
Theorem active_frontier:
 acalls ^ent [f;enc xs;Nil] (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])
Proof
 ‘acalls ^fo [f;enc xs;blanks (LENGTH xs);Sym 82]
    (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])’ by
 (mp_tac (SPEC “xs:datum list” active_actuals_run) >> simp [enc_def,canonical_def] >> step "fold" 1) >>
 pop_assum mp_tac >> mp_tac (SPEC “xs:datum list” active_holes_run) >>
 simp [GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "enter" 2
QED
Definition legal_def:
 legal sigs key ⇔ ∃f ps vs. key = enc [f;enc ps] ∧ MEM (f,LENGTH ps) sigs ∧ LIST_REL holds ps vs
End
Definition bounded_def:
 bounded sigs hist key ⇔ legal sigs key ∧ (hist = [] ⇒ MEM key (MAP (UNCURRY canonical) sigs))
End
Definition uniqueArity_def:
 uniqueArity sigs ⇔ ∀f m n. MEM (f,m) sigs ∧ MEM (f,n) sigs ⇒ m=n
End
Theorem blanks_ok:
 ∀n. ∃ps vs. blanks n = enc ps ∧ LENGTH ps = n ∧ LIST_REL holds ps vs
Proof
 Induct >> simp [blanks_def,enc_def] >> pop_assum strip_assume_tac >> qexistsl_tac [‘Sym 9::ps’,‘Nil::vs’] >> simp [enc_def,holds_any]
QED
Theorem bounded_blank:
 MEM (f,n) sigs ⇒ bounded sigs [] (canonical f n)
Proof
 strip_tac >> simp [bounded_def,legal_def,MEM_MAP] >> reverse conj_tac
 >- (qexists_tac ‘(f,n)’ >> simp []) >>
 mp_tac (Q.SPEC ‘n’ blanks_ok) >> strip_tac >> qexistsl_tac [‘f’,‘ps’,‘vs’] >> simp [canonical_def]
QED
Theorem compatible_history:
 uniqueArity sigs ∧ MEM (f,LENGTH ps) sigs ∧ EVERY (legal sigs) h ⇒ EVERY (ancestor f ps) h
Proof
 rw [EVERY_MEM,ancestor_def] >> fs [EVERY_MEM,legal_def,uniqueArity_def] >>
 res_tac >> metis_tac []
QED
Theorem shapes_total:
 ∀xs. EVERY (tidy okey) xs ⇒
 ∃ps vs. LIST_REL (λx p. acalls ^sh [x] p) xs ps ∧ LIST_REL holds ps vs
Proof
 Induct >> simp [] >>
 rpt strip_tac >> res_tac >> drule tidy_parts >> strip_tac >>
 qexistsl_tac [‘p::ps’,‘v::vs’] >> simp []
QED
Theorem prune_tidy:
 ∀ps xs. EVERY (tidy okey) xs ⇒ EVERY (tidy okey) (prune ps xs)
Proof Induct >> Cases_on ‘xs’ >> simp [prune_def] >> rw [] >> simp []
QED
Theorem tidy_edge:
 okey k ∧ EVERY (tidy okey) xs ⇒ tidy okey (enc [Sym 39;k;enc xs;why])
Proof
 strip_tac >> simp [enc_def] >> irule tidy_other >> simp [] >>
 ‘EVERY (scanned F okey) xs’ by (fs [EVERY_MEM] >> metis_tac [tidy_parts]) >>
 drule scan_list >> simp [scanned_def] >> strip_tac >>
 qexists_tac ‘k::ks’ >> simp [scan_edge]
QED


Theorem enter_productive:
 uniqueArity sigs ∧ MEM (f,LENGTH xs) sigs ∧ EVERY (legal sigs) h ∧
 EVERY (tidy (bounded sigs h)) xs ⇒
 ∃y. acalls ^ent [f;enc xs;enc h] y ∧ tidy (bounded sigs h) y
Proof
 strip_tac >> Cases_on ‘h’
 >- (qexists_tac ‘enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82]’ >>
     fs [enc_def,REWRITE_RULE [enc_def] active_frontier] >>
     irule (REWRITE_RULE [enc_def] tidy_edge) >> simp [bounded_blank]) >>
 drule shapes_total >> strip_tac >>
 ‘LENGTH ps = LENGTH xs’ by metis_tac [LIST_REL_LENGTH] >>
 ‘EVERY (ancestor f ps) (h'::t)’ by metis_tac [compatible_history] >>
 drule_all enter_ok >> strip_tac >> qexists_tac ‘edgeD f rs xs why’ >>
 simp [edgeD_def] >> irule tidy_edge >> simp [prune_tidy,bounded_def,legal_def] >>
 metis_tac [LIST_REL_LENGTH]
QED

val [un,bi,pr,pj]=map path ["unary","binary","primitive","project"];
val joinImp=prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
Theorem known_lit:
 acalls ^kn [quoteD a] (Sym 1)
Proof simp [quoteD_def] >> direct "known"
QED
Theorem known_other:
 (plain x ∨ (∃a c z. x = vw a c z)) ⇒ acalls ^kn [x] (Sym 0)
Proof rw [plain_def,vw_def,enc_def] >> direct "known"
QED
Theorem unary_call:
 acalls ^un [opn;a;enc [quoteD a]] y ⇒ acalls ^pr [opn;enc [quoteD a]] y
Proof
 mp_tac known_lit >> simp [quoteD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "primitive" 2
QED
Theorem binary_call:
 acalls ^bi [opn;a;z;enc [quoteD a;quoteD z]] y ⇒ acalls ^pr [opn;enc [quoteD a;quoteD z]] y
Proof
 mp_tac known_lit >> mp_tac (Q.INST [‘a’|->‘z’] known_lit) >>
 simp [quoteD_def,enc_def] >> MATCH_MP_TAC joinImp >> MATCH_MP_TAC joinImp >> step "primitive" 3
QED
Theorem dynamic_call:
 acalls ^kn [z] (Sym 0) ⇒ acalls ^pr [opn;enc [quoteD a;z]] (Cell opn (enc [quoteD a;z]))
Proof mp_tac known_lit >> simp [quoteD_def,enc_def] >> MATCH_MP_TAC joinImp >> step "primitive" 2
QED
Theorem plain_call:
 plain x ⇒ acalls ^pr [opn;Cell x rest] (Cell opn (Cell x rest))
Proof
 strip_tac >>
 ‘acalls ^kn [x] (Sym 0)’ by metis_tac [known_other] >>
 pop_assum mp_tac >> fs [plain_def] >> gvs [] >> step "primitive" 1
QED
Theorem view_call:
 acalls ^pj [opn;vw a c z;Cell (vw a c z) rest] y ⇒ acalls ^pr [opn;Cell (vw a c z) rest] y
Proof simp [vw_def,enc_def] >> step "primitive" 1
QED
Theorem folded_tidy:
 folded e y ∧ tidy okey e ⇒ tidy okey y
Proof metis_tac [folded_def,tidy_quote]
QED
Theorem split_tidy:
 tidy okey x ⇒ plain x ∨ (∃v. x = quoteD v) ∨
 (∃a c z u v. x = vw a c z ∧ holds a u ∧ holds c v ∧ scanned F okey z)
Proof simp [tidy_def]
QED
Theorem literal_head:
 (rest = [] ∨ (∃z. rest = [z] ∧ tidy okey z)) ∧ tidy okey (Cell opn (enc (quoteD a::rest))) ⇒
 ∃y. acalls ^pr [opn;enc (quoteD a::rest)] y ∧ tidy okey y
Proof
 strip_tac >> gvs []
 >- metis_tac [unary_ok,unary_call,folded_tidy] >>
 qpat_x_assum ‘tidy okey z’ (strip_assume_tac o MATCH_MP split_tidy)
 >- metis_tac [known_other,dynamic_call]
 >- (gvs [] >> metis_tac [binary_ok,binary_call,folded_tidy])
 >> metis_tac [known_other,dynamic_call]
QED
Theorem head_total:
 (t = [] ∨ (∃z. t = [z] ∧ tidy okey z)) ⇒ tidy okey h ⇒
 tidy okey (Cell opn (enc (h::t))) ⇒
 ∃y. acalls ^pr [opn;enc (h::t)] y ∧ tidy okey y
Proof
 disch_tac >> disch_tac >> disch_tac >>
 qpat_x_assum ‘tidy okey h’ (strip_assume_tac o MATCH_MP split_tidy)
 >- (gvs [enc_def] >> metis_tac [plain_call])
 >- (gvs [] >> metis_tac [literal_head])
 >> gvs [enc_def] >> metis_tac [view_call,project_total]
QED

Theorem primitive_total:
 (LENGTH xs = 1 ∨ LENGTH xs = 2) ∧ (opn = Sym 7 ⇒ LENGTH xs = 2) ∧
 opn ≠ Sym 8 ∧ opn ≠ Sym 38 ∧ opn ≠ Sym 39 ∧ EVERY (tidy okey) xs ⇒
 ∃y. acalls ^pr [opn;enc xs] y ∧ tidy okey y
Proof
 disch_tac >>
 ‘tidy okey (Cell opn (enc xs))’ by
 (Cases_on ‘opn = Sym 7’ >-
   (Cases_on ‘xs’ >> fs [] >> Cases_on ‘t’ >> gvs [enc_def,REWRITE_RULE [enc_def] tidy_cons])
  >> irule ordinary >> fs []) >>
 Cases_on ‘xs’ >> fs [] >> gvs [] >> irule head_total >> simp [] >>
 Cases_on ‘t’ >> gvs []
QED

val _=export_theory();
