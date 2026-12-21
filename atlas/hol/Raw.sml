fun entry name = valOf(List.find(fn (s,_,_,_,_)=>s=name) rules);
fun eqn name = #5(entry name);
fun path name = #2(entry name);
val [wk,psh,sn,rm,sl,cl,st,mn,hl,ent,fl,ac,kn] =
 map path ["work","push","seen","room","select","collect","start","main","holes","enter","fold","actuals","known"];
Definition calls_def:
 calls i xs v ⇔ yields (λn. run atlasOnline n i xs unused) v
End
Definition enc_def:
 (enc [] = Nil) ∧ (enc (x::xs) = Cell x (enc xs))
End
val sim = [pairD_def,bind_ret,headD_def,tailD_def,equalD_def,truth_def,branch_def,enc_def];
fun execute name = simp (eqn name :: sim);
Theorem empty_work:
 calls ^wk [p;Nil;ds] ds
Proof
 simp [calls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute "work"
QED
Theorem skip_work:
 calls ^sn [k;ds] (Sym 1) ∧ calls ^wk [p;todo;ds] v ⇒
 calls ^wk [p;Cell (Cell k (Cell h Nil)) todo;ds] v
Proof
 simp [calls_def,yields_def] >> strip_tac >> qexists_tac ‘SUC (b+b')’ >>
 Cases >> execute "work" >> strip_tac >> ‘b ≤ n ∧ b' ≤ n’ by decide_tac >> simp sim
QED

val joinImp = prove(“(a ∧ b ⇒ c) ⇒ a ⇒ b ⇒ c”,metis_tac []);
fun step name num =
 let val vs=List.tabulate(num,fn j=>mk_var("b"^String.implode(List.tabulate(j,fn _=> #"'")),“:num”))
     val bound=foldl (fn (x,t)=>“^x + ^t”) “0:num” vs
     val le=list_mk_conj(map(fn x=>“^x ≤ (n:num)”) vs)
 in simp [calls_def,yields_def] >> strip_tac >> EXISTS_TAC “SUC ^bound” >>
    Cases >> execute name >> strip_tac >> (SUBGOAL_THEN le STRIP_ASSUME_TAC >- decide_tac) >> simp sim end;
Theorem expand_work:
 calls ^sn [k;ds] (Sym 0) ∧ calls ^rm [p;h] (truth c) ∧
 calls ^sl [p;k;if c then Cell k h else Nil] row ∧
 calls ^psh [p;k;h;todo;ds;row] v ⇒
 calls ^wk [p;Cell (Cell k (Cell h Nil)) todo;ds] v
Proof Cases_on ‘c’ >> simp [truth_def] >> step "work" 4
QED
Definition rowD_def:
 rowD k ps e = Cell k (Cell ps (Cell e Nil))
End
Theorem push_work:
 calls ^cl [e;Cell k h;todo] more ∧ calls ^wk [p;more;Cell (rowD k ps e) ds] v ⇒
 calls ^psh [p;k;h;todo;ds;rowD k ps e] v
Proof simp [rowD_def] >> step "push" 2
QED
Theorem room_run:
 ∀p h. calls ^rm [enc p;enc h] (truth (LENGTH h < LENGTH p))
Proof
 Induct >> Cases_on ‘h’ >> simp [enc_def,truth_def] >>
 TRY (simp [calls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute "room" >> NO_TAC) >>
 gen_tac >> first_x_assum (qspec_then ‘t’ mp_tac) >> simp [truth_def] >> step "room" 1
QED

Definition recordsD_def:
 (recordsD f g [] = Nil) ∧
 (recordsD f g ((k,h)::ds) = Cell (rowD k (f k h) (g k h)) (recordsD f g ds))
End
Definition tasks_def:
 (tasks [] = Nil) ∧
 (tasks ((k,h)::ts) = Cell (Cell k (Cell (enc h) Nil)) (tasks ts))
End
fun direct name = simp [calls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> execute name;
Theorem seen_run:
 ∀ds. calls ^sn [k;recordsD f g ds] (truth (MEM k (MAP FST ds)))
Proof
 Induct >- (simp [recordsD_def,truth_def] >> direct "seen") >>
 gen_tac >> PairCases_on ‘h’ >> Cases_on ‘k = h0’ >>
 simp [recordsD_def,rowD_def,truth_def] >- direct "seen" >>
 qpat_x_assum ‘calls _ _ _’ mp_tac >> simp [truth_def] >> step "seen" 1
QED
Theorem start_run:
 calls ^wk [p;tasks [(k,[])];Nil] ds ⇒
 calls ^st [p;k] (Cell k (Cell ds Nil))
Proof simp [tasks_def,enc_def] >> step "start" 1
QED
Definition rootKey_def:
 rootKey s = enc [Sym 2;enc [enc [Sym 8;s];Sym 9]]
End
Theorem main_run:
 calls ^st [p;rootKey s] v ⇒ calls ^mn [p;s] v
Proof simp [rootKey_def,enc_def] >> step "main" 1
QED
Definition blanks_def:
 (blanks 0 = Nil) ∧ (blanks (SUC n) = Cell (Sym 9) (blanks n))
End
Theorem holes_run:
 ∀xs. calls ^hl [enc xs] (blanks (LENGTH xs))
Proof
 Induct >- (simp [blanks_def,enc_def] >> direct "holes") >>
 gen_tac >> pop_assum mp_tac >> simp [blanks_def,enc_def] >> step "holes" 1
QED
Theorem actuals_run:
 ∀xs. calls ^ac [enc xs;blanks (LENGTH xs)] (enc xs)
Proof
 ‘calls ^kn [Sym 9] (Sym 0)’ by
 (simp [calls_def,yields_def] >> qexists_tac ‘1’ >> Cases >> simp (pairD_def :: eqn "known" :: sim)) >>
 Induct >- (simp [blanks_def,enc_def] >> direct "actuals") >>
 gen_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
 simp [blanks_def,enc_def,GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "actuals" 2
QED
Definition canonical_def:
 canonical f n = enc [f;blanks n]
End
Theorem frontier:
 calls ^ent [f;enc xs;Nil] (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])
Proof
 ‘calls ^fl [f;enc xs;blanks (LENGTH xs);Sym 82]
    (enc [Sym 39;canonical f (LENGTH xs);enc xs;Sym 82])’ by
 (mp_tac (SPEC “xs:datum list” actuals_run) >> simp [enc_def,canonical_def] >> step "fold" 1) >>
 pop_assum mp_tac >> mp_tac (SPEC “xs:datum list” holes_run) >>
 simp [GSYM AND_IMP_INTRO] >> MATCH_MP_TAC joinImp >> step "enter" 2
QED



open pred_setTheory;
Definition local_steps_def:
 local_steps p next a f g ⇔ closed next a ∧
 ∀k h. (k,h) ∈ a ⇒
   calls ^sl [enc p;k;if LENGTH h < LENGTH p then Cell k (enc h) else Nil]
        (rowD k (f k h) (g k h)) ∧
   ∀todo. calls ^cl [g k h;Cell k (enc h);tasks todo]
                      (tasks (children next k h ++ todo))
End
Theorem visit_run:
 local_steps p next a f g ⇒
 ∀todo ds out. visit next todo ds out ⇒ set todo ⊆ a ⇒
 calls ^wk [enc p;tasks todo;recordsD f g ds] (recordsD f g out)
Proof
 strip_tac >> ho_match_mp_tac visit_ind >> simp [tasks_def,recordsD_def,empty_work,INSERT_SUBSET] >>
 rpt strip_tac
 >- (irule skip_work >> fs [] >>
     mp_tac (Q.SPEC ‘ds’ (INST_TYPE [alpha |-> “:datum list”] seen_run)) >> simp [truth_def]) >>
 ‘set (children next k h ++ todo) ⊆ a’ by
 (fs [local_steps_def,closed_def,children_def,SUBSET_DEF,MEM_MAP] >> rw [] >> metis_tac []) >>
 fs [local_steps_def] >>
 irule expand_work >> conj_tac
 >- (mp_tac (Q.SPEC ‘ds’ (INST_TYPE [alpha |-> “:datum list”] seen_run)) >> simp [truth_def]) >>
 qexistsl_tac [‘LENGTH h < LENGTH p’,‘rowD k (f k h) (g k h)’] >>
 first_x_assum (qspecl_then [‘k’,‘h’] mp_tac) >> simp [] >> strip_tac >> simp [room_run] >>
 irule push_work >> qexists_tac ‘tasks (children next k h ++ todo)’ >> simp [recordsD_def] >>
 fs [recordsD_def]
QED
Definition generated_def:
 generated p s next f g (out:(datum # datum list) list) ⇔
 calls ^mn [enc p;s] (enc [rootKey s;recordsD f g out]) ∧
 ALL_DISTINCT (MAP FST out) ∧ MEM (rootKey s) (MAP FST out) ∧
 ∀k h. MEM (k,h) out ⇒ set (next k h) ⊆ set (MAP FST out)
End
Definition frontier_keys_def:
 frontier_keys p next sigs ⇔
 ∀k h x. LENGTH p ≤ LENGTH h ∧ MEM x (next k h) ⇒
   MEM x (MAP (UNCURRY canonical) sigs)
End
Theorem online_termination:
 local_steps p next a f g ∧ (rootKey s,[]) ∈ a ∧ frontier_keys p next sigs ⇒
 ∃out. generated p s next f g out
Proof
 strip_tac >>
 ‘∃out. visit next [(rootKey s,[])] [] out’ by
 (irule termination >> qexistsl_tac [‘LENGTH p’,‘set (MAP (UNCURRY canonical) sigs)’] >>
  fs [frontier_keys_def] >> metis_tac []) >>
 qexists_tac ‘out’ >> simp [generated_def] >>
 imp_res_tac visit_closed >> fs [INSERT_SUBSET] >>
 simp [enc_def] >> irule main_run >> irule start_run >>
 drule visit_run >> disch_then (qspecl_then [‘[(rootKey s,[])]’,‘[]’,‘out’] mp_tac) >>
 simp [recordsD_def,INSERT_SUBSET]
QED

(* A whole family with no productivity assumptions. The tail is arbitrary.
   The first definition returns quoted data, including nested syntax. *)
val [pa,dr] = map path ["params","drive"];
Theorem parameters:
 calls ^pa [enc [a;arg];enc [enc [Sym 8;s];Sym 9]] (enc [arg])
Proof
 ‘calls ^pa [Nil;Nil] Nil’ by direct "params" >>
 ‘calls ^kn [Sym 9] (Sym 0)’ by direct "known" >>
 ‘calls ^pa [enc [arg];enc [Sym 9]] (enc [arg])’ by
 (pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "params" 2) >>
 ‘calls ^kn [enc [Sym 8;s]] (Sym 1)’ by (simp [enc_def] >> direct "known") >>
 pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "params" 2
QED
Theorem literal_select:
 calls ^sl [enc (rowD (Sym 2) (enc [a;arg]) (enc [Sym 8;z])::p);rootKey s;h]
       (rowD (rootKey s) (enc [arg]) (enc [Sym 8;z]))
Proof
 ‘calls ^dr [enc [Sym 8;z];enc [a;arg];enc [enc [Sym 8;s];Sym 9];h] (enc [Sym 8;z])’
   by (simp [enc_def] >> direct "drive") >>
 pop_assum mp_tac >> mp_tac parameters >> simp [enc_def,rowD_def,rootKey_def] >>
 MATCH_MP_TAC joinImp >> step "select" 2
QED
Theorem literal_terminates:
 ∃out. generated (rowD (Sym 2) (enc [aa;arg]) (enc [Sym 8;z])::p) s
    (λk h. []) (λk h. enc [arg]) (λk h. enc [Sym 8;z]) out
Proof
 mp_tac (Q.INST [‘p’ |-> ‘rowD (Sym 2) (enc [aa;arg]) (enc [Sym 8;z])::p’,
   ‘a’ |-> ‘{(rootKey s,[])}’,‘sigs’|->‘[]’,‘next’|->‘λk h. []’,
   ‘f’|->‘λk h. enc [arg]’,‘g’|->‘λk h. enc [Sym 8;z]’] online_termination) >> impl_tac >| [ALL_TAC,simp []] >>
 simp [local_steps_def,closed_def,frontier_keys_def,children_def,literal_select] >>
 rpt gen_tac >> simp [enc_def] >> direct "collect"
QED




(* scan F describes an expression. scan T describes an argument spine.
   Edge arguments are pushed last-to-first by gather. Quotes are opaque. *)
val ga = path "gather";
Inductive scan:
[~atom:] scan F (Sym idnum) []
[~quote:] scan F (Cell (Sym 8) rest) []
[~view:] scan F e ks ⇒ scan F (Cell (Sym 38) (Cell shape (Cell e rest))) ks
[~edge:] scan T args ks ⇒
 scan F (Cell (Sym 39) (Cell k (Cell args rest))) (k::ks)
[~compound:] tag ≠ Sym 38 ∧ tag ≠ Sym 8 ∧ tag ≠ Sym 39 ∧ scan T args ks ⇒
 scan F (Cell tag args) ks
[~nil:] scan T Nil []
[~cons:] scan F x xs ∧ scan T y ys ⇒ scan T (Cell x y) (ys ++ xs)
End
Definition pushes_def:
 (pushes h [] todo = todo) ∧
 (pushes h (k::ks) todo = Cell (Cell k (Cell h Nil)) (pushes h ks todo))
End
Theorem pushes_append:
 ∀ks. pushes h (ks ++ js) todo = pushes h ks (pushes h js todo)
Proof Induct >> simp [pushes_def]
QED
Theorem scan_run:
 ∀mode e ks. scan mode e ks ⇒ ∀h todo.
 calls (if mode then ^ga else ^cl) [e;h;todo] (pushes h ks todo)
Proof
 ho_match_mp_tac scan_ind >> simp [pushes_def,pushes_append] >> rpt strip_tac
 >- direct "collect"
 >- direct "collect"
 >- (first_x_assum (qspecl_then [‘h’,‘todo’] mp_tac) >> step "collect" 1)
 >- (first_x_assum (qspecl_then [‘h’,‘todo’] mp_tac) >> step "collect" 1)
 >- (qpat_x_assum ‘∀h todo. _’ (qspecl_then [‘h’,‘todo’] mp_tac) >> step "collect" 1)
 >- direct "gather" >>
 qpat_x_assum ‘∀h todo. calls _ [e';_;_] _’ (qspecl_then [‘h’,‘pushes h ks todo’] mp_tac) >>
 qpat_x_assum ‘∀h todo. calls _ [e;_;_] _’ (qspecl_then [‘h’,‘todo’] mp_tac) >>
 MATCH_MP_TAC joinImp >> step "gather" 2
QED
Theorem pushes_tasks:
 ∀ks. pushes (Cell k (enc h)) ks (tasks todo) =
       tasks (MAP (λx. (x,k::h)) ks ++ todo)
Proof Induct >> simp [pushes_def,tasks_def,enc_def]
QED
Theorem collect_run:
 scan F e (next k h) ⇒
 calls ^cl [e;Cell k (enc h);tasks todo] (tasks (children next k h ++ todo))
Proof
 strip_tac >> drule scan_run >> disch_then (qspecl_then [‘Cell k (enc h)’,‘tasks todo’] mp_tac) >> simp [pushes_tasks,children_def]
QED


Inductive parametersD:
[~empty:] parametersD Nil Nil Nil
[~static:] parametersD vs pats dyn ⇒
 parametersD (Cell x vs) (Cell (enc [Sym 8;z]) pats) dyn
[~shaped:] parametersD vs pats dyn ⇒
 parametersD (Cell x vs) (Cell (Cell (Sym 86) parts) pats) (Cell x dyn)
[~dynamic:] parametersD vs pats dyn ⇒
 parametersD (Cell x vs) (Cell (Sym 9) pats) (Cell x dyn)
End
Theorem parameter_run:
 ∀vs pats dyn. parametersD vs pats dyn ⇒ calls ^pa [vs;pats] dyn
Proof
 ho_match_mp_tac parametersD_ind >> rpt strip_tac
 >- direct "params"
 >- (‘calls ^kn [enc [Sym 8;z]] (Sym 1)’ by (simp [enc_def] >> direct "known") >>
     pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "params" 2)
 >- (‘calls ^kn [Cell (Sym 86) parts] (Sym 0)’ by direct "known" >>
     pop_assum mp_tac >> pop_assum mp_tac >> MATCH_MP_TAC joinImp >> step "params" 2) >>
 ‘calls ^kn [Sym 9] (Sym 0)’ by direct "known" >>
 pop_assum mp_tac >> pop_assum mp_tac >> simp [enc_def] >> MATCH_MP_TAC joinImp >> step "params" 2
QED
