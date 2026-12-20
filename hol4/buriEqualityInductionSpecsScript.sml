open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory buriNativeHelpersTheory
     buriEqualityInductionOracleTheory buriEqualityInductionModelTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionEquationsInputTheory
     buriEqualityInductionTheoryInputTheory buriEqualityInductionKernelInputTheory
     buriNativeTheory;
val _ = new_theory "buriEqualityInductionSpecs";

Definition runtime_names_def:
 runtime_names = ["kl:=";"kl:_scm.assert-boolean";"kl:symbol?";"kl:str"]
End
Definition runtime_def:
 runtime = FILTER (\d. MEM (FST d) runtime_names) helpers ++
   [("kl:not",Def ["x"] (If (Var "x") (Lit (Boolean F)) (Lit (Boolean T))))]
End
Definition program_def:
 program = eq1_kernel_program ++ eq1_equations_program ++ eq1_base_program ++
           eq1_theory_program ++ runtime
End
Definition names_def:
 names = MAP FST program
End
Definition defined_def:
 defined s = MEM s names
End
Definition ask_def:
 ask = oracle program defined
End
Definition def_of_def:
 def_of name = case lookup program name of SOME d => d | NONE => Def [] (Lit Nil)
End

val goals = [
 ("defined_lookup", ``!s. defined s = IS_SOME (lookup program s)``),
 ("ask_unfold", ``!k s vs d. lookup program s = SOME d ==>
   ask (SUC k) s vs =
     if LENGTH (params d) = LENGTH vs then
       step defined (ask k) (arguments (params d) vs) (body d)
     else NONE``),
 ("some_inj", ``!a b:value. SOME a = SOME b ==> a = b``),
 ("bool_inj", ``!a b. Boolean a = Boolean b ==> a = b``),
 ("bind_hit", ``!rho s v. bind rho s v s = SOME v``),
 ("bind_miss", ``!rho s v t. t <> s ==> bind rho s v t = rho t``),
 ("ask_eq", ``!k a b v. ask k "kl:=" [a;b] = SOME v ==> v = Boolean (same a b)``),
 ("ask_assert", ``!k w u. ask k "kl:_scm.assert-boolean" [w] = SOME u ==>
 ?b. w = Boolean b /\ u = Boolean b``),
 ("ask_symbol", ``!k w u. ask k "kl:symbol?" [w] = SOME u ==> u = Boolean (is_sym w)``),
 ("ask_not", ``!k w u. ask k "kl:not" [w] = SOME u ==>
 u = Boolean (case w of Boolean F => T | _ => F)``),
 ("ask_member", ``!k x ys v. ask k "kl:buri.member?" [x;ys] = SOME v ==> v = Boolean (r_mem x ys)``),
 ("ask_unique", ``!k ys v. ask k "kl:buri.unique?" [ys] = SOME v ==> v = Boolean (r_uniq ys)``),
 ("ask_append", ``!k xs ys v. ask k "kl:buri.append" [xs;ys] = SOME v ==> v = r_app xs ys``),
 ("ask_revh", ``!k xs a v. ask k "kl:buri.rev-h" [xs;a] = SOME v ==> v = r_revh xs a``),
 ("ask_rev", ``!k xs v. ask k "kl:buri.rev" [xs] = SOME v ==> v = r_revh xs Nil``),
 ("ask_get", ``!k key xs v. ask k "kl:buri.get" [key;xs] = SOME v ==> v = r_get key xs``),
 ("ask_keys", ``!k xs v. ask k "kl:buri.keys" [xs] = SOME v ==> v = r_keys xs``),
 ("ask_remove", ``!k key xs v. ask k "kl:buri.remove" [key;xs] = SOME v ==> v = r_remove key xs``),
 ("ask_allsym", ``!k xs v. ask k "kl:buri.all-symbols?" [xs] = SOME v ==> v = Boolean (r_allsym xs)``),
 ("ask_nat", ``!k n v. ask k "kl:buri.nat?" [n] = SOME v ==>
 v = Boolean F \/ (v = Boolean T /\ ?z. n = Integer z /\ (0 <= z))``),
 ("ask_signature", ``!k v. ask k "kl:buri.signature" [] = SOME v ==> v = signature_value``),
 ("ask_constructors", ``!k v. ask k "kl:buri.constructors" [] = SOME v ==> v = constructors_value``),
 ("ask_rules", ``!k v. ask k "kl:buri.rules" [] = SOME v ==> v = rules_value``),
 ("ask_theory", ``!k v. ask k "kl:buri.theory" [] = SOME v ==> v = theory_value``),
 ("ask_sig", ``!k f ss v. ask k "kl:buri.sig" [f;ss] = SOME v ==> v = r_sig f ss``),
 ("ask_sorting", ``!k.
 (!t ctx v. ask k "kl:buri.sort" [t;ctx] = SOME v ==> v = r_sort t ctx) /\
 (!g xs ctx v. ask k "kl:buri.sort-app" [g;xs;ctx] = SOME v ==> v =
   case sig_parts g of SOME (sorts,r) => if r_args xs sorts ctx then found r else missing | NONE => missing) /\
 (!xs ss ctx v. ask k "kl:buri.args?" [xs;ss;ctx] = SOME v ==> v = Boolean (r_args xs ss ctx))``),
 ("ask_sort", ``!k t ctx v. ask k "kl:buri.sort" [t;ctx] = SOME v ==> v = r_sort t ctx``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionSpecs.EqualityInductionSpecs." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionSpecs.EqualityInductionSpecs." goals;
val _ = export_theory();
