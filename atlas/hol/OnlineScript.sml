open HolKernel Parse boolLib bossLib listTheory pred_setTheory SpecializeTheory
 MachineTheory ClockTheory InlineTheory GenerateTheory AtlasReplayTheory
 BridgeTheory AgendaTheory RawTheory LinkTheory PipelineTheory;
val _=new_theory "Online";

(* The proof for each row can appeal only to relations on its callees.
   The worklist theorem discharges coverage even for mutually recursive keys. *)
Definition laws_def:
 laws p q u v s next out R ⇔
 (∀k h. MEM (k,h) out ⇒ R k (run p 0) (run q 0)) ∧
 (∀k h f g. MEM (k,h) out ∧ (∀j. MEM j (next k h) ⇒ R j f g) ⇒
    R k (p f) (q g)) ∧
 (∀f g. R (rootKey s) f g ⇒ ∀d. g v [d] unused = f u [s;d] unused)
End
Definition graphR_def:
 graphR out R f g ⇔ ∀k. MEM k (MAP FST out) ⇒ R k f g
End
Theorem graph_accepts:
 generated src s next ps body out ∧ laws p q u v s next out R ⇒
 accepts p q u v s (graphR out R)
Proof
 simp [generated_def,laws_def,graphR_def,accepts_def] >>
 strip_tac >> simp [graphR_def] >> rpt conj_tac
 >- (rw [MEM_MAP,pairTheory.EXISTS_PROD] >> metis_tac []) >>
 TRY (rpt strip_tac >> first_x_assum irule >> metis_tac [] >> NO_TAC) >>
 rpt gen_tac >> strip_tac >> simp [MEM_MAP,pairTheory.EXISTS_PROD] >>
 rw [] >> fs [SUBSET_DEF] >> metis_tac []
QED
Theorem graph_correct:
 generated src s next ps body out ∧
 linked (enc [rootKey s;recordsD ps body out]) j ir ∧
 (∀n. normal n source i 2 (run p n u)) ∧
 (∀n. normal n (decodeK ir) j 1 (run q n v)) ∧
 laws p q u v s next out R ⇒
 ∀x w obs. completes source i [s;x] w obs ⇔ completes (decodeK ir) j [x] w obs
Proof
 strip_tac >> imp_res_tac graph_accepts >> drule_all clock_sound >> simp []
QED

(* If the preceding projection implements specialization to src at every
   depth, the next projection emits exactly the driver result. *)
Definition projection_def:
 projection machine i src ⇔ ∃prog path.
 (∀n. normal n machine i 1 (run prog n path)) ∧
 (∀n d. run prog n path [d] unused =
        run atlasOnline n [F;F;F;F;F] [src;d] unused)
End
Theorem emission:
 projection machine i (enc src) ∧ generated src s next ps body out ⇒
 emits machine i s (enc [rootKey s;recordsD ps body out])
Proof
 simp [projection_def,generated_def,calls_def,emits_def] >>
 strip_tac >> drule_all run_stage >> simp []
QED
Theorem total_stage:
 projection machine i (enc src) ∧ local_steps src next a ps body ∧
 (rootKey s,[]) ∈ a ∧ frontier_keys src next sigs ⇒
 ∃out. generated src s next ps body out ∧
 emits machine i s (enc [rootKey s;recordsD ps body out])
Proof metis_tac [online_termination,emission]
QED
Theorem correct_stage:
 projection machine ci (enc src) ∧ generated src s next ps body out ∧
 linked (enc [rootKey s;recordsD ps body out]) j ir ∧
 (∀n. normal n source i 2 (run p n u)) ∧
 (∀n. normal n (decodeK ir) j 1 (run q n v)) ∧
 laws p q u v s next out R ⇒
 builds machine ci s (decodeK ir) j ∧
 ∀x w obs. completes source i [s;x] w obs ⇔ completes (decodeK ir) j [x] w obs
Proof
 strip_tac >> conj_tac >- metis_tac [emission,stage_intro] >>
 drule_all graph_correct >> simp []
QED
fun instance name machine sound =
 let val depth = “depth:num”
     val bridge = GEN depth (List.last (CONJUNCTS (SPEC depth machine)))
     val [_,p,i,_,_] = snd(strip_comb (#2(dest_forall (concl bridge))))
     val eq = #2(strip_forall(concl sound))
     val [prog,_,path,_,_] = snd(strip_comb(lhs eq))
     val [_,_,_,xs,_] = snd(strip_comb(rhs eq))
     val src = hd(fst(listSyntax.dest_list xs))
 in save_thm(name,prove(“projection ^p ^i ^src”,
    PURE_REWRITE_TAC [projection_def] >> EXISTS_TAC prog >> EXISTS_TAC path >>
    ACCEPT_TAC (CONJ bridge sound))) end;
val _=instance "F3" generator_machine generator_sound;
val _=instance "F2" compiler_machine compiler_sound;
val _=export_theory();
