open HolKernel Parse boolLib bossLib listTheory stringTheory optionTheory AtlasSourceTheory
     AtlasSourceParseTheory buriKLSyntaxTheory;
val _=let
 fun ensure b s=if b then () else raise Fail s
 fun inspect thy name=let val th=DB.fetch thy name in
  ensure (null(hyp th) andalso null(free_vars(concl th)) andalso
    (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))) name;
  print ("BEGIN "^name^"\n");print_thm th;print ("\nPASS "^name^"\n");th end
 fun exact thy (name,t)=ensure (aconv (concl(inspect thy name)) t) name
 val _=app (fn th=>ensure (null(DB.axioms th)) th)
   ["AtlasSourceExecution","buriKLControl","buriKLPrimitives","buriKLMetatheory","AtlasSource","AtlasSourceParse","buriKLSyntax","buriKLParse","buriObservation","buriKLValue"]
 fun checkFile (path,th)=let val f=BinIO.openIn path
   val s=Byte.bytesToString (BinIO.inputAll f before BinIO.closeIn f)
   in ensure (aconv (stringSyntax.fromMLstring s) (rhs(concl th))) path end
 val _=app checkFile [("check.shen",shenFile_def),("checker.kl",psFile_def),
  ("stock.kl",stockFile_def),("registered.kl",registeredFile_def),
  ("observed.kl",observedFile_def),("installed.kl",actualFile_def),("lowered.kl",lowerFile_def)]
 val _=app (exact "AtlasSource") [
 ("binder_freshness",“freshS (block shenFile)”),
 ("checker_compilation",“compileS (block shenFile)=SOME psFile”),
 ("capture_fidelity",“compileS (block shenFile)=SOME observedFile ∧ observedFile=registeredFile ∧
   registeredFile=stockFile ∧ stockFile=psFile”),
 ("installed_capture",“compareS actualFile lowerFile”),
 ("entry_unchanged",“∃xs ys. readS psFile=SOME [L F xs] ∧ readS actualFile=SOME [L F ys] ∧
 LENGTH xs=10 ∧ LENGTH ys=10 ∧ EL 9 xs=EL 9 ys ∧ xs≠ys”)]
 val _=app (exact "AtlasSourceParse") [
 ("source_parse",“fromShen = decodeS psFile ∧ fromShen = decodeS observedFile ∧
 fromShen = decodeS registeredFile ∧ fromShen = decodeS stockFile”),
 ("parsed_bindings",“closedDefsS fromShen ∧ closedDefsS (decodeS actualFile)”), 
 ("parsed_entry",“IS_SOME fromShen ∧ IS_SOME (decodeS actualFile) ∧
 OPTION_MAP (EL 9) fromShen = OPTION_MAP (EL 9) (decodeS actualFile)”)]
 val _=ignore (inspect "AtlasSourceParse" "source_signatures")
 val _=app (fn n=>ignore(inspect "AtlasSourceExecution" n))
   ["install_steps","source_install","source_run","installed_order","source_table"]
 in print "PASS AtlasSource\n" end;
