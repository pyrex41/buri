open HeapTheory ClosureRowsTheory;
fun heapProofWith extra name =
 let val pdef = coreFile (name^"_src") (name^".coreast")
     val qdef = decodeFile name (name^".ast")
     val inp = TextIO.openIn (name^".rows")
     val rd = defineClosed (name^"_rows") (Parse.Term [QUOTE(TextIO.inputAll inp)])
     val _ = TextIO.closeIn inp
     val root = TextIO.openIn (name^".root")
     fun read ty = Parse.typedTerm [QUOTE(valOf(TextIO.inputLine root))] ty
     val i = read “:num”
     val j = read “:num”
     val s = read “:datum”
     val _ = TextIO.closeIn root
     val (p,q,c) = (lhs(concl pdef),lhs(concl qdef),lhs(concl rd))
     val files = checkBytes name pdef qdef i j
     val rules = [shape_pair, shape_prim, shape_seq, shape_branch,
       shape_localK, shape_lambda, shape_thunk, shape_invoke, shape_handleK,
       shape_fix, shape_call, shape_value]
     val reduce = simp [leaf_def,allocOK_def,captures_def,used_def,opens_def,
                        cold_def,rd,pdef,qdef]
     fun solve g = (FIRST (map irule rules) >> reduce >>
           rpt (conj_tac ORELSE gen_tac ORELSE disch_tac) >>
           (solve ORELSE (EVAL_TAC >> NO_TAC) ORELSE (fn g => (print_term (#2 g); NO_TAC g)))) g
     val cov = prove(“covered ^p ^q ^c”,rw [covered_def,rd] >> gvs [] >> solve)
     val seal = MATCH_MP shape_sealed cov
     val family = “shape ^p ^q ^c”
     val derive = MATCH_MP (prove(
        “covered ^p ^q ^c ⇒ ∀l a r b. ^family l a r b ⇒ derives ^p ^q ^family l a r b”,
        metis_tac [shape_derivation])) cov
     val acc = prove(“heapAccept ^p ^q ^i ^j ^s ^family”,
         PURE_REWRITE_TAC [heapAccept_def] >> conj_tac >- ACCEPT_TAC seal >>
         simp [pdef,qdef] >> gen_tac >> irule (PURE_REWRITE_RULE [pdef,qdef] derive) >> solve)
     fun store suffix th = ignore(save_thm(name^suffix,closed th))
     val _ = store "_coverage" cov
     val _ = store "_enter" (MATCH_MP indirect_call cov)
     val simRule = MATCH_MP symbolic_row cov
     val checks = TextIO.openIn (name^".checks")
     fun next ty = Parse.typedTerm [QUOTE(valOf(TextIO.inputLine checks))] ty
     fun certifyRows k =
       case TextIO.inputLine checks of NONE => TextIO.closeIn checks
       | SOME line =>
       let val vars = String.tokens Char.isSpace line
           val u = next “:num” and v = next “:num”
           val xs = next “:datum list” and ys = next “:datum list”
           val goal = list_mk_forall(map (fn d=>mk_var(d,“:datum”)) vars,
             “∀n w t. worlds ^family w t ⇒
               agrees ^family (entryK ^p ^u ^xs n w) (entryK ^q ^v ^ys n t)”)
           val th = prove(goal,
             rpt gen_tac >> simp [entryK_def,pdef,qdef] >>
             rpt strip_tac >> irule (SIMP_RULE std_ss [sim_def,pdef,qdef] simRule) >>
             simp [] >> solve)
           val _ = store ("_row_"^Int.toString k) th
       in certifyRows (k+1) end
     val _ = certifyRows 0
     val _ = extra name cov pdef qdef c solve
     val _ = store "_heap_accepted" acc
     val _ = store "_files" (CONJ files (MATCH_MP heap_client_sound acc))
     val _ = store "_heap_sound" (MATCH_MP heap_specialization_sound acc)
     val _ = store "_clients" (MATCH_MP heap_client_sound acc)
 in print ("HEAP "^name^" accepted\n") end;
val heapProof = heapProofWith (fn _ => fn _ => fn _ => fn _ => fn _ => fn _ => ());
