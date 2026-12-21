load "CertifiedTheory";
load "InlineTestTheory";
val _ = let
  val theories = ["Specialize","Machine","Clock","Inline","AtlasRows","InlineTest",
                  "AtlasReplay","Bridge","Certified"]
  fun audit th =
    if null (hyp th) andalso null (free_vars (concl th)) andalso
       (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) then ()
    else raise Fail "open or untrusted theorem"
  fun inspect name =
    if null (DB.axioms name) then print ("NO LOCAL AXIOMS "^name^"\n")
    else raise Fail ("unexpected axioms in "^name)
  fun family (name,count) = List.tabulate(count,fn i=>name^"_"^Int.toString(i+1))
  val members = List.concat (map family [("fast",3),("compat",3),("hosts",3),("five",5),("seven",7)])
  fun cert name suffix = DB.fetch "Certified" (name^suffix)
  fun check name =
    let val rows = cert name "_heap_rows"
        val _ = audit rows
        val _ = audit (cert name "_heap_entry")
        val _ = audit (DB.fetch "Bridge" (name^"_machine"))
        val _ = audit (DB.fetch "Bridge" (name^"_decoded"))
        val rs=CONJUNCTS rows
        val callbacks=length (filter (fn th=>is_imp (#2(strip_forall(concl th)))) rs)
    in print ("RELOADED "^name^" "^Int.toString(length rs)^" callback rows "^Int.toString callbacks^"\n");
       (length rs,callbacks) end
  val _ = app inspect theories
  val _ = app (audit o GEN_ALL) [InlineTheory.clock_sound, AtlasRowsTheory.row_sound, AtlasRowsTheory.ready_sound,
    AtlasRowsTheory.inline_sound]
  val _ = app audit [InlineTestTheory.effectful_inline,InlineTestTheory.unequal_fuel,InlineTestTheory.duplicated_argument_refuted]
  val _ = app (fn name => audit (cert name "_heap_projections")) members
  val counts = map check ("generator"::"compiler"::members)
  val _ = if foldl (fn ((n,m),(i,j))=>(n+i,m+j)) (0,0) counts = (4395,126) then ()
          else raise Fail "wrong equation counts"
in print "CLOCK AUDIT PASS\n" end;
