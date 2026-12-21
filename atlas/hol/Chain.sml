open LabelsTheory IntegrityTheory HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
     ClockTheory InlineTheory GenerateTheory LinkTheory PipelineTheory CertifiedTheory
     StageFilesTheory ResolvedTheory MemberRunsTheory CompilerRunTheory BridgeTheory;

fun secure th =
 if null(hyp th) andalso null(free_vars(concl th)) andalso
    (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) then th
 else raise Fail "open statement or unsafe dependency";
fun args t = snd(strip_comb t);
fun storeResult name th = save_thm(name,secure th);
fun stage name result linked decoded =
 let val [p,i,x,v]=args(concl result)
     val [_,j,ir]=args(concl linked)
     val q=rhs(concl decoded)
     val _=storeResult (name^"_only_output") (MATCH_MP exact_output result)
     val _=storeResult (name^"_unique_keys") (MATCH_MP no_duplicates linked)
     val intro=INST [“p:functions”|->p,“i:num”|->i,“x:datum”|->x,“v:datum”|->v,
                     “j:num”|->j,“ir:functions”|->ir,“q:functions”|->q] stage_intro
     val th=MP (MP (MP intro result) linked) decoded
 in storeResult (name^"_built") th end;

val compilerBuilt=stage "compiler" compiler_emitted compiler_linked compiler_decoded;
(* Equality of the exact serialized line lists is included only once for
   the two large programs. The entries in builds name those same constants. *)
fun checkFile code id file =
 let val [_,naming,actual]=args(lhs(concl file))
 in if aconv code actual andalso aconv id (rand naming) then secure file
    else raise Fail "file or entry does not correspond to stage" end;
val [gen,gi,lang,compiler,ci]=args(concl compilerBuilt);
val _=storeResult "compiler_files_and_build"
  (LIST_CONJ [compilerBuilt,generator_ordered,compiler_ordered,checkFile gen gi generator_files,checkFile compiler ci compiler_files]);

fun member name result linked decoded files entry =
 let val built=stage name result linked decoded
     val [_,_,cfg,prog,idx]=args(concl built)
     val source=“coreSystem”
     val intro=INST [“gen:functions”|->gen,“gi:num”|->gi,“lang:datum”|->lang,
          “compiler:functions”|->compiler,“ci:num”|->ci,“member:functions”|->prog,
          “mi:num”|->idx,“cfg:datum”|->cfg,“source:functions”|->source,“si:num”|->“0:num”] pipeline_intro
     val pipeline=MP (MP (MP intro compilerBuilt) built) entry
     val _=storeResult (name^"_pipeline") pipeline
     val _=storeResult (name^"_release") (LIST_CONJ [pipeline,DB.fetch "Labels" (name^"_ordered"),checkFile prog idx files])
 in print("PIPELINE "^name^"\n") end;
