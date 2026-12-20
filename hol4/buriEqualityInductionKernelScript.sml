open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory buriArithmeticTheory buriNativeTheory
     buriEqualityInductionModelTheory;
val _ = new_theory "buriEqualityInductionKernel";

Definition checked_def:
 checked = Symbol "checked"
End
Definition verdict_def:
 verdict vv = ((vv = checked) \/ (?s. vv = rejected s) \/ vv = L [sym "unknown";sym "proof-budget"])
End
Definition is_checked_def:
 is_checked vv = (case vv of Symbol s => ("checked" = s) | _ => F)
End
Definition rewrite_parts_def:
 rewrite_parts st = (case st of
   Pair (Symbol t) (Pair path (Pair dir (Pair ref (Pair sub Nil)))) =>
   if ("rewrite" = t) then SOME (((path,dir),ref),sub) else NONE
 | _ => NONE)
End
Definition equation_parts_def:
 equation_parts e = (case e of
   Pair (Symbol t) (Pair a (Pair b Nil)) => if ("equation" = t) then SOME (a,b) else NONE
 | _ => NONE)
End
Definition direction_def:
 direction d = (case d of
   Symbol s => if ("forward" = s) then SOME T else if ("reverse" = s) then SOME F else NONE
 | _ => NONE)
End
Definition r_steps_def:
 r_steps l r steps ctx hs ls (n:int) = (case steps of
   Nil => if same l r then checked else rejected "conclusion-mismatch"
 | Pair st rest =>
   if (0:int) = n then L [sym "unknown";sym "proof-budget"] else
   (case rewrite_parts st of
     SOME (((path,dir),ref),sub) =>
     (case (equation_parts (r_inst (r_resolve ref hs ls) sub ctx),direction dir) of
       (SOME (a,b),SOME fwd) =>
       (case tagged "replaced" (if fwd then r_replace l path a b else r_replace l path b a) of
         SOME l' => r_steps l' r rest ctx hs ls (n-1)
       | NONE => rejected "rewrite-does-not-match")
     | _ => rejected "invalid-rule-instance")
   | NONE => rejected "malformed-rewrite")
 | _ => rejected "malformed-rewrite")
End
Definition case_parts_def:
 case_parts c = (case c of
   Pair ctor (Pair cnames (Pair steps Nil)) => SOME ((ctor,cnames),steps) | _ => NONE)
End
Definition ctor_parts_def:
 ctor_parts c = (case c of Pair ctor (Pair sorts Nil) => SOME (ctor,sorts) | _ => NONE)
End
Definition r_cases_def:
 r_cases ctors cases X ctx l r ls (n:int) = (case (ctors,cases) of
   (Nil,Nil) => checked
 | (Pair c ctors',Pair d cases') => (case (ctor_parts c,case_parts d) of
     (SOME (ctor,sorts),SOME ((ctor',cnames),steps)) =>
     if same ctor ctor' then
       if r_allsym cnames /\ r_uniq cnames /\ r_fresh cnames (r_keys ctx) then
         (case tagged "zipped" (r_zip cnames sorts) of
           SOME bs =>
           let G = r_remove X ctx in
           let inst = one X (Pair ctor' (r_vars cnames)) in
           let res = r_steps (r_subst l inst) (r_subst r inst) steps (r_app bs G) (r_ihyps bs X G l r) ls n in
           if is_checked res then r_cases ctors' cases' X ctx l r ls n else res
         | NONE => rejected "constructor-arity")
       else rejected "induction-variable-capture"
     else rejected "missing-or-wrong-induction-case"
   | _ => rejected "missing-or-wrong-induction-case")
 | _ => rejected "missing-or-wrong-induction-case")
End
Definition expr_ctors_def:
 expr_ctors = L [L [sym "lit";L [sym "nat"]];L [sym "add";L [sym "expr";sym "expr"]];
 L [sym "mul";L [sym "expr";sym "expr"]]]
End
Definition r_theorem_def:
 r_theorem ctx l r proof ls n = (case proof of
   Pair (Symbol t) (Pair steps Nil) =>
   if ("direct" = t) then r_steps l r steps ctx Nil ls n else rejected "malformed-proof"
 | Pair (Symbol t) (Pair X (Pair cases Nil)) =>
   if ("induct" = t) then
     if same (r_get X ctx) (found (sym "expr")) then r_cases expr_ctors cases X ctx l r ls n
     else rejected "unsupported-induction-sort"
   else rejected "malformed-proof"
 | _ => rejected "malformed-proof")
End
Definition theorem_parts_def:
 theorem_parts t = (case t of
   Pair (Symbol s) (Pair name (Pair ctx (Pair l (Pair r (Pair proof Nil))))) =>
   if ("theorem" = s) then SOME ((((name,ctx),l),r),proof) else NONE
 | _ => NONE)
End
Definition accepted_def:
 accepted out = L [sym "accepted";sym "generic-equations";out]
End
Definition r_bundle_def:
 r_bundle b ls (n:int) = (case b of
   Nil => accepted (r_revh ls Nil)
 | Pair t rest => (case theorem_parts t of
     SOME ((((name,ctx),l),r),proof) =>
     if is_sym name /\ is_missing (r_rule name ls) then
       if r_goal ctx l r then
         let vv = r_theorem ctx l r proof ls n in
         if is_checked vv then r_bundle rest (Pair (L [name;ctx;l;r]) ls) n else vv
       else rejected "ill-sorted-theorem"
     else rejected "duplicate-or-invalid-name"
   | NONE => rejected "malformed-bundle")
 | _ => rejected "malformed-bundle")
End
Definition r_check_bundle_def:
 r_check_bundle thy bundle budget = if same thy theory_value then
 (case budget of Integer z => if 0 <= z then r_bundle bundle Nil z else rejected "invalid-budget"
 | _ => rejected "invalid-budget")
 else rejected "theory-mismatch"
End
Definition entry_ok_def:
 entry_ok e = ?name ctx l r. e = L [name;ctx;l;r] /\ is_sym name = T /\
 r_goal ctx l r = T /\ valid ctx l r
End
Definition all_ok_def:
 all_ok ls = !e. entry_in e ls ==> entry_ok e
End
Definition lemmas_true_def:
 lemmas_true ls = !rho. rules_true rho ls
End
val goals = [
 ("checked_is", ``!vv. is_checked vv = T ==> vv = checked``),
 ("steps_verdict", ``!steps l r ctx hs ls n. verdict (r_steps l r steps ctx hs ls n)``),
 ("cases_verdict", ``!ctors cases X ctx l r ls n. verdict (r_cases ctors cases X ctx l r ls n)``),
 ("theorem_verdict", ``!ctx l r proof ls n. verdict (r_theorem ctx l r proof ls n)``),
 ("lemmas_true_of", ``!ls. all_ok ls ==> lemmas_true ls``),
 ("equation_shape", ``!e a b. equation_parts e = SOME (a,b) ==> e = L [sym "equation";a;b]``),
 ("steps_sound", ``!steps l r ctx hs ls n. r_steps l r steps ctx hs ls n = checked ==>
 !rho. env_ok rho ctx ==> table_true rho hs ls ==> denote rho l = denote rho r``),
 ("cases_sound", ``!ctors cases X ctx l r ls n. r_cases ctors cases X ctx l r ls n = checked ==>
 lemmas_true ls ==> !c ctor sorts. entry_in c ctors ==> ctor_parts c = SOME (ctor,sorts) ==>
 is_sym ctor = T ==> case_ok ctx X l r ctor sorts``),
 ("sort_cases", ``!t ctx. r_sort t ctx = missing \/ ?s. r_sort t ctx = found s``),
 ("same_nil_l", ``!a. same Nil a = T ==> a = Nil``),
 ("goal_parts", ``!ctx l r. r_goal ctx l r = T ==>
 r_ctx ctx = T /\ (?s. r_sort l ctx = found s) /\ (?s. r_sort r ctx = found s)``),
 ("theorem_sound", ``!ctx l r proof ls n. r_theorem ctx l r proof ls n = checked ==>
 r_goal ctx l r = T ==> lemmas_true ls ==> valid ctx l r``),
 ("revh_member", ``!ls acc e. entry_in e (r_revh ls acc) ==> entry_in e ls \/ entry_in e acc``),
 ("bundle_sound", ``!b ls n out. all_ok ls ==> r_bundle b ls n = accepted out ==> all_ok out``),
 ("check_bundle_sound", ``!thy bundle budget out. r_check_bundle thy bundle budget = accepted out ==>
 same thy theory_value = T /\ all_ok out``),
 ("stale_theory_rejected", ``!thy bundle budget. same thy theory_value = F ==>
 r_check_bundle thy bundle budget = rejected "theory-mismatch"``),
 ("false_lemma_never_accepted", ``!thy bundle budget out name.
 r_check_bundle thy bundle budget = accepted out ==>
 ~ entry_in (L [name;L [L [sym "x";sym "nat"]];buriEqualityInductionModel$v "x";ap "succ" [buriEqualityInductionModel$v "x"]]) out``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionKernel.EqualityInductionKernel." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionKernel.EqualityInductionKernel." goals;
val _ = export_theory();
