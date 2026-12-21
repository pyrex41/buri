val _=computeLib.upd_compset intReduce.add_int_compset;
Definition example_def:
 example : functions = [(2,[10;11],IfK (Var 10)
   (Prim AddK (More (Quoted (Num 7)) (More (Quoted (Num 8)) (Lit Nil))))
   (Prim PerformK (More (Var 11) (Lit Nil))))]
End
val (false,plan,_,sound)=AtlasSelect.select “example” “2:num” “Sym 1” NONE;
val _=save_thm("fallback_sound",sound);
Theorem folded_example:
 ^plan = Specialized (Drive$optimize example) 10 11 (Sym 1)
   (View (View (View (View (Quoted (Num 15))))))
Proof
 simp [specialize_def,example_def,DriveTheory.drive_def,OptimizeTheory.choose_def,
       OptimizeTheory.foldK_def] >> EVAL_TAC
QED
Theorem overflow_retained:
 Optimize$reduce2 AddK (Num 2305843009213693951) (Num 1) = NONE
Proof EVAL_TAC
QED
(* Exercise both branches using a real compiler certificate. *)
val admission=ReleaseTheory.compiler_admitted;
val [source,idx,input,candidate]=snd(strip_comb(concl admission));
val [target,entry]=snd(strip_comb candidate);
val (true,_,_,selected)=AtlasSelect.select source idx input (SOME(target,entry,admission));
val _=save_thm("selected_compiler",selected);
val (false,_,_,wrong)=AtlasSelect.select source idx input
  (SOME(target,entry,ReleaseTheory.generator_admitted));
val _=save_thm("wrong_certificate_fallback",wrong);
open PipelineTheory;
Theorem checked_pipeline:
 builds gen gi lang comp ci ∧ builds comp ci cfg code j ∧
 publish p i cfg (Linked code j) ⇒
 pipeline gen gi lang comp ci cfg code j p i
Proof simp [pipeline_def] >> metis_tac [publish_sound,finish_link]
QED
val _=export_theory();
