load "BoundaryTheory";
load "SitesTheory";
load "LexicalTheory";
load "LiveTheory";
load "ReleaseTheory";
load "IdentityTheory";
load "ChoiceTheory";
load "AgendaTheory";
val _ = let
 fun inspect thy =
   if null (DB.axioms thy) then print ("NO LOCAL AXIOMS "^thy^"\n")
   else raise Fail ("local axioms in "^thy)
 fun check thy name =
   let val th=GEN_ALL (DB.fetch thy name)
   in if null(hyp th) andalso null(free_vars(concl th)) andalso
          (Tag.isDisk(Thm.tag th) orelse Tag.isEmpty(Thm.tag th))
      then print ("SEALED "^thy^"."^name^"\n")
      else raise Fail ("open or untrusted theorem "^name) end
 in
 app inspect ["Specialize","Machine","Clock","Inline","Heap","Generate","Link","Order",
  "Pipeline","Bridge","AtlasReplay","CoreRead","Universal","Depth","Front","Lexical",
  "Sites","Split","Witness","Boundary","Live","Release","Gate","Publish","Drive","Optimize","Sharing","Identity","Choice","Agenda"];
 app (fn (t,ns)=>app (check t) ns)
  [("Front",["frontend","universal_source"]),
   ("CoreRead",["read_pack","table_read","raw_entry"]),
   ("Universal",["universal_generation","universal_clients"]),
   ("Depth",["deepen","completion","deterministic"]),
   ("Lexical",["pin_free"]),("Sites",["ordered_table"]),
   ("Witness",["splitCompiler_emitted","split_emitted","sharedCompiler_emitted","shared_emitted"]),
   ("Boundary",["online_counterexample","repaired_pipeline","repair_worlds","reject_split","certified_repair"]),
   ("Sharing",["helper_shared","fence_eval"]),
   ("Identity",["key_independent","emitted_fence","anchor_eval","anchor_fresh"]),
   ("Optimize",["choose_ok","fold_ok"]),
   ("Drive",["drive_sound","optimize_all"]),
   ("Publish",["specialize_sound","closure_clients","optimizing_projections"]),
   ("Gate",["publish_sound","total_optimizing_release","frontend_release"]),
   ("Agenda",["termination","visit_closed"]),
   ("Choice",["fallback_sound","folded_example","overflow_retained","selected_compiler","wrong_certificate_fallback","checked_pipeline"]),
   ("Live",["live_artifacts","live_capture"])];
 app (check "Release") ["generator_admitted","compiler_admitted"];
 app (fn (p,n)=>app (check "Release") (List.tabulate(n,fn j=>p^"_"^Int.toString(j+1)^"_admitted")))
     [("fast",3),("compat",3),("hosts",3),("five",5),("seven",7)];
 print "UNIVERSAL AUDIT PASS\n"
 end;
