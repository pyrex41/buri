load "stringSyntax";
load "ChainTheory";
val _ = let
  val theories=["Specialize","Machine","Clock","Inline","AtlasRows","AtlasReplay",
    "Certified","Bridge","Generate","Link","Pipeline","Integrity","Resolved",
    "Order","Labels","PrintStage","StageFiles","Try","MemberValues","CompilerRun","MemberRuns","Chain"]
  fun inspect theory =
    if null(DB.axioms theory) then print ("NO LOCAL AXIOMS "^theory^"\n")
    else raise Fail ("unexpected axioms in "^theory)
  fun checked theory name =
    let val th=DB.fetch theory name
    in if null(hyp th) andalso null(free_vars(concl th)) andalso
          (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) then th
       else raise Fail ("open or untrusted theorem "^name) end
  fun bytes path =
    let val file=BinIO.openIn path
    in Byte.bytesToString(BinIO.inputAll file) before BinIO.closeIn file end
  fun verify path tm =
    let val s=String.concat(map stringSyntax.fromHOLstring (fst(listSyntax.dest_list tm)))
    in if s=bytes path then size s else raise Fail ("wrong bytes "^path) end
  fun files name stem =
    let val _ = checked "Labels" (name^"_ordered") in
    let val (k,s)=pairSyntax.dest_pair(rhs(concl(checked "StageFiles" (name^"_files"))))
        val kl=verify (stem^".kl") k
        val sh=verify (stem^".shen") s
    in print("BYTES "^name^" "^Int.toString kl^" "^Int.toString sh^"\n") end end
  fun stage name =
    let val isGen=name="compiler"
        val _=checked (if isGen then "Try" else "MemberValues") (name^"_source_value")
        val _=checked (if isGen then "CompilerRun" else "MemberRuns") (name^"_emitted")
        val _=checked "Resolved" (name^"_linked")
        val _=checked "Bridge" (name^"_decoded")
        val _=app (fn s=>ignore(checked "Chain" (name^s))) ["_only_output","_unique_keys","_built"]
    in () end
  fun family (p,n) = List.tabulate(n,fn i=>(p,Int.toString(i+1)))
  val ms=List.concat(map family [("fast",3),("compat",3),("hosts",3),("five",5),("seven",7)])
  fun member (p,i) =
    let val name=p^"_"^i
        val _=stage name
        val _=files name ("../../build/"^p^"/out/member"^i)
        val _=checked "Chain" (name^"_pipeline")
        val _=checked "Chain" (name^"_release")
        val _=checked "Certified" (name^"_heap_projections")
    in print("RELOADED "^name^"\n") end
  val _=app inspect theories
  val _=stage "compiler"
  val _=files "generator" "../../out/generator"
  val _=files "compiler" "../../out/system-compiler"
  val _=checked "Chain" "compiler_files_and_build"
  val _=app member ms
in print "STAGE AUDIT PASS\n" end;
