open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory buriArithmeticTheory buriNativeTheory;
val _ = new_theory "buriEqualityInductionModel";

Definition sym_def:
 sym s = Symbol s
End
Definition found_def:
 found vv = L [Symbol "found";vv]
End
Definition missing_def:
 missing = Symbol "missing"
End
Definition is_sym_def:
 is_sym vv = (case vv of Symbol _ => T | _ => F)
End
Definition var_of_def:
 var_of t = (case t of Pair (Symbol s) (Pair x Nil) => if ("v" = s) then SOME x else NONE
 | _ => NONE)
End
Definition tagged_def:
 tagged tag vv = (case vv of Pair (Symbol s) (Pair x Nil) => if (tag = s) then SOME x else NONE
 | _ => NONE)
End
Definition r_mem_def:
 r_mem x ys = (case ys of Pair y r => same x y \/ r_mem x r | _ => F)
End
Definition r_uniq_def:
 r_uniq ys = (case ys of Pair y r => ~ (r_mem y r) /\ r_uniq r | _ => T)
End
Definition r_app_def:
 r_app xs ys = (case xs of Pair x r => Pair x (r_app r ys) | _ => ys)
End
Definition r_revh_def:
 r_revh xs a = (case xs of Pair x r => r_revh r (Pair x a) | _ => a)
End
Definition r_get_def:
 r_get k xs = (case xs of Pair (Pair j (Pair vv Nil)) r => if same k j then found vv else r_get k r
 | _ => missing)
End
Definition r_keys_def:
 r_keys xs = (case xs of Pair (Pair k (Pair _ Nil)) r => Pair k (r_keys r) | _ => Nil)
End
Definition r_remove_def:
 r_remove k xs = (case xs of Pair (Pair j (Pair vv Nil)) r => if same k j then r else Pair (Pair j (Pair vv Nil)) (r_remove k r)
 | _ => Nil)
End
Definition r_allsym_def:
 r_allsym xs = (case xs of Nil => T | Pair x r => is_sym x /\ r_allsym r | _ => F)
End
Definition r_fresh_def:
 r_fresh xs ys = (case xs of Pair x r => ~ (r_mem x ys) /\ r_fresh r ys | _ => T)
End
Definition sorts_value_def:
 sorts_value = L [sym "nat";sym "expr";sym "stack";sym "code";sym "outcome"]
End
Definition signature_value_def:
 signature_value = L [
 L [sym "zero";Nil;sym "nat"]; L [sym "succ";L [sym "nat"];sym "nat"];
 L [sym "lit";L [sym "nat"];sym "expr"]; L [sym "add";L [sym "expr";sym "expr"];sym "expr"];
 L [sym "mul";L [sym "expr";sym "expr"];sym "expr"];
 L [sym "nil";Nil;sym "stack"]; L [sym "cons";L [sym "nat";sym "stack"];sym "stack"];
 L [sym "halt";Nil;sym "code"]; L [sym "push";L [sym "nat";sym "code"];sym "code"];
 L [sym "plus";L [sym "code"];sym "code"]; L [sym "times";L [sym "code"];sym "code"];
 L [sym "ok";L [sym "stack"];sym "outcome"]; L [sym "fault";Nil;sym "outcome"];
 L [sym "nadd";L [sym "nat";sym "nat"];sym "nat"]; L [sym "nmul";L [sym "nat";sym "nat"];sym "nat"];
 L [sym "eval";L [sym "expr"];sym "nat"]; L [sym "compile";L [sym "expr";sym "code"];sym "code"];
 L [sym "run";L [sym "code";sym "stack"];sym "outcome"]]
End
Definition constructors_value_def:
 constructors_value = L (MAP sym ["zero";"succ";"lit";"add";"mul";"nil";"cons";"halt";"push";"plus";"times";"ok";"fault"])
End
Definition v_def:
 v x = L [sym "v";sym x]
End
Definition ap_def:
 ap f xs = L (sym f::xs)
End
Definition rule_value_def:
 rule_value name vars lhs rhs = L [sym name;L (MAP (\p. L [sym (FST p);sym (SND p)]) vars);lhs;rhs]
End
Definition rules_value_def:
 rules_value = L [
 rule_value "nadd-zero" [("y","nat")] (ap "nadd" [ap "zero" [];v "y"]) (v "y");
 rule_value "nadd-succ" [("x","nat");("y","nat")] (ap "nadd" [ap "succ" [v "x"];v "y"]) (ap "succ" [ap "nadd" [v "x";v "y"]]);
 rule_value "nmul-zero" [("y","nat")] (ap "nmul" [ap "zero" [];v "y"]) (ap "zero" []);
 rule_value "nmul-succ" [("x","nat");("y","nat")] (ap "nmul" [ap "succ" [v "x"];v "y"]) (ap "nadd" [v "y";ap "nmul" [v "x";v "y"]]);
 rule_value "eval-lit" [("n","nat")] (ap "eval" [ap "lit" [v "n"]]) (v "n");
 rule_value "eval-add" [("a","expr");("b","expr")] (ap "eval" [ap "add" [v "a";v "b"]]) (ap "nadd" [ap "eval" [v "a"];ap "eval" [v "b"]]);
 rule_value "eval-mul" [("a","expr");("b","expr")] (ap "eval" [ap "mul" [v "a";v "b"]]) (ap "nmul" [ap "eval" [v "a"];ap "eval" [v "b"]]);
 rule_value "compile-lit" [("n","nat");("k","code")] (ap "compile" [ap "lit" [v "n"];v "k"]) (ap "push" [v "n";v "k"]);
 rule_value "compile-add" [("a","expr");("b","expr");("k","code")] (ap "compile" [ap "add" [v "a";v "b"];v "k"]) (ap "compile" [v "a";ap "compile" [v "b";ap "plus" [v "k"]]]);
 rule_value "compile-mul" [("a","expr");("b","expr");("k","code")] (ap "compile" [ap "mul" [v "a";v "b"];v "k"]) (ap "compile" [v "a";ap "compile" [v "b";ap "times" [v "k"]]]);
 rule_value "run-halt" [("s","stack")] (ap "run" [ap "halt" [];v "s"]) (ap "ok" [v "s"]);
 rule_value "run-push" [("n","nat");("k","code");("s","stack")] (ap "run" [ap "push" [v "n";v "k"];v "s"]) (ap "run" [v "k";ap "cons" [v "n";v "s"]]);
 rule_value "run-plus" [("k","code");("x","nat");("y","nat");("s","stack")] (ap "run" [ap "plus" [v "k"];ap "cons" [v "y";ap "cons" [v "x";v "s"]]]) (ap "run" [v "k";ap "cons" [ap "nadd" [v "x";v "y"];v "s"]]);
 rule_value "run-times" [("k","code");("x","nat");("y","nat");("s","stack")] (ap "run" [ap "times" [v "k"];ap "cons" [v "y";ap "cons" [v "x";v "s"]]]) (ap "run" [v "k";ap "cons" [ap "nmul" [v "x";v "y"];v "s"]]);
 rule_value "plus-empty" [("k","code")] (ap "run" [ap "plus" [v "k"];ap "nil" []]) (ap "fault" []);
 rule_value "plus-short" [("k","code");("x","nat")] (ap "run" [ap "plus" [v "k"];ap "cons" [v "x";ap "nil" []]]) (ap "fault" []);
 rule_value "times-empty" [("k","code")] (ap "run" [ap "times" [v "k"];ap "nil" []]) (ap "fault" []);
 rule_value "times-short" [("k","code");("x","nat")] (ap "run" [ap "times" [v "k"];ap "cons" [v "x";ap "nil" []]]) (ap "fault" [])]
End
Definition theory_value_def:
 theory_value = L [sym "buri-arith-1";signature_value;constructors_value;rules_value]
End
Definition r_sig_def:
 r_sig f ss = (case ss of Pair (Pair g (Pair a (Pair r Nil))) rest => if same f g then L [sym "signature";a;r] else r_sig f rest
 | _ => missing)
End
Definition sig_parts_def:
 sig_parts vv = (case vv of Pair (Symbol s) (Pair a (Pair r Nil)) => if ("signature" = s) then SOME (a,r) else NONE
 | _ => NONE)
End
Definition r_sort_def:
 (r_sort t ctx = (case var_of t of SOME x => r_get x ctx
 | NONE => (case t of Pair f args => (case sig_parts (r_sig f signature_value) of SOME (sorts,r) => if r_args args sorts ctx then found r else missing
     | NONE => missing)
   | _ => missing))) /\
 (r_args xs ss ctx = (case (xs,ss) of (Nil,Nil) => T
 | (Pair a xs,Pair s ss) => same (r_sort a ctx) (found s) /\ r_args xs ss ctx
 | (_,_) => F))
Termination
 WF_REL_TAC `measure (\x. case x of
   INL p => value_size (FST p)
 | INR q => value_size (FST q))` >>
 rw[] >> gvs[value_size_def]
End
Definition r_ctxh_def:
 r_ctxh ctx = (case ctx of Nil => T
 | Pair (Pair x (Pair s Nil)) r => is_sym x /\ r_mem s sorts_value /\ r_ctxh r
 | _ => F)
End
Definition r_ctx_def:
 r_ctx ctx = (r_ctxh ctx /\ r_uniq (r_keys ctx))
End
Definition subst_var_def:
 subst_var x b = (case tagged "found" b of SOME t => t | NONE => L [sym "v";x])
End
Definition r_subst_def:
 (r_subst t sub = (case var_of t of SOME x => subst_var x (r_get x sub)
 | NONE => (case t of Pair f args => Pair f (r_substs args sub)
   | other => other))) /\
 (r_substs a sub = (case a of Pair u r => Pair (r_subst u sub) (r_substs r sub) | Nil => Nil | other => other))
Termination
 WF_REL_TAC `measure (\x. case x of
   INL p => value_size (FST p)
 | INR q => value_size (FST q))` >>
 rw[] >> gvs[value_size_def]
End
Definition r_substitution_def:
 r_substitution vars sub ctx = (case (vars,sub) of (Nil,Nil) => T
 | (Pair (Pair x (Pair s Nil)) vs,Pair (Pair x' (Pair t Nil)) ss) =>
   if same x x' then same (r_sort t ctx) (found s) /\ r_substitution vs ss ctx else F
 | (_,_) => F)
End
Definition r_rule_def:
 r_rule n rs = (case rs of Pair (Pair m (Pair vs (Pair l (Pair r Nil)))) rest => if same n m then L [sym "rule";vs;l;r] else r_rule n rest
 | _ => missing)
End
Definition mismatch_def:
 mismatch = Symbol "mismatch"
End
Definition rejected_def:
 rejected why = L [sym "rejected";sym why]
End
Definition r_zip_def:
 r_zip xs ys = (case (xs,ys) of (Nil,Nil) => L [sym "zipped";Nil]
 | (Pair x xs,Pair y ys) => (case tagged "zipped" (r_zip xs ys) of SOME zs => L [sym "zipped";Pair (L [x;y]) zs] | NONE => mismatch)
 | _,_ => mismatch)
End
Definition r_vars_def:
 r_vars ns = (case ns of Pair n r => Pair (L [sym "v";n]) (r_vars r) | _ => Nil)
End
Definition one_def:
 one x t = L [L [x;t]]
End
Definition r_ihyps_def:
 r_ihyps bs x g l r = (case bs of Pair (Pair a (Pair (Symbol e) Nil)) rest =>
   if ("expr" = e)
   then Pair (L [a;g;r_subst l (one x (L [sym "v";a]));r_subst r (one x (L [sym "v";a]))]) (r_ihyps rest x g l r)
   else r_ihyps rest x g l r
 | Pair _ rest => r_ihyps rest x g l r
 | _ => Nil)
End
Definition r_resolve_def:
 r_resolve ref hs ls = (case ref of Pair (Symbol t) (Pair n Nil) =>
   if ("definition" = t) then r_rule n rules_value
   else if ("hypothesis" = t) then r_rule n hs
   else if ("lemma" = t) then r_rule n ls else missing
 | _ => missing)
End
Definition r_inst_def:
 r_inst rl sub ctx = (case rl of Pair (Symbol t) (Pair vs (Pair l (Pair r Nil))) =>
   if ("rule" = t) then
     if r_substitution vs sub ctx then L [sym "equation";r_subst l sub;r_subst r sub]
     else rejected "invalid-substitution"
   else rejected "unknown-rule"
 | _ => rejected "unknown-rule")
End
Definition r_head_def:
 r_head x ts = (case tagged "replaced" x of SOME t => L [sym "replaced-args";Pair t ts] | NONE => mismatch)
End
Definition r_tail_def:
 r_tail t x = (case tagged "replaced-args" x of SOME ts => L [sym "replaced-args";Pair t ts] | NONE => mismatch)
End
Definition r_rapp_def:
 r_rapp f x = (case tagged "replaced-args" x of SOME ts => L [sym "replaced";Pair f ts] | NONE => mismatch)
End
(* Share the nested Rocq traversal with r_rarg. Both calls decrease
   the combined sizes of the term or argument list and remaining path. *)
Definition r_replace_def:
 (r_replace t path a b = (case path of Nil => if same t a then L [sym "replaced";b] else mismatch
 | Pair i is => (case var_of t of SOME _ => mismatch
   | NONE => (case (t,i) of (Pair f args,Integer z) => if 0 <= z then r_rapp f (r_rarg args z is a b) else mismatch
     | (_,_) => mismatch))
 | _ => mismatch)) /\
 (r_rarg args z is a b = (case args of Pair x xs => if 0 = z then r_head (r_replace x is a b) xs else r_tail x (r_rarg xs (z-1) is a b)
 | _ => mismatch))
Termination
 WF_REL_TAC `measure (\x. case x of
   INL p => value_size (FST p) + value_size (FST (SND p))
 | INR q => value_size (FST q) + value_size (FST (SND (SND q))))` >>
 rw[] >> gvs[value_size_def]
End
Definition is_missing_def:
 is_missing vv = (case vv of Symbol s => (s = "missing") | _ => F)
End
Definition r_goal_def:
 r_goal ctx l r = (r_ctx ctx /\ ~ (is_missing (r_sort l ctx)) /\ same (r_sort l ctx) (r_sort r ctx))
End
Datatype:
 datum = DNat num | DExpr buriArithmetic$expr | DStack (num list) | DCode code | DOut buriArithmetic$outcome
End
Definition sname_def:
 sname d = (case d of DNat _ => "nat" | DExpr _ => "expr" | DStack _ => "stack" | DCode _ => "code" | DOut _ => "outcome")
End
Definition apply_fn_def:
 apply_fn f ds =
 if (f = "zero") then (case ds of [] => SOME (DNat 0) | _ => NONE) else
 if (f = "succ") then (case ds of [DNat n] => SOME (DNat (SUC n)) | _ => NONE) else
 if (f = "lit") then (case ds of [DNat n] => SOME (DExpr (buriArithmetic$Lit n)) | _ => NONE) else
 if (f = "add") then (case ds of [DExpr a;DExpr b] => SOME (DExpr (buriArithmetic$Add a b)) | _ => NONE) else
 if (f = "mul") then (case ds of [DExpr a;DExpr b] => SOME (DExpr (buriArithmetic$Mul a b)) | _ => NONE) else
 if (f = "nil") then (case ds of [] => SOME (DStack []) | _ => NONE) else
 if (f = "cons") then (case ds of [DNat n;DStack s] => SOME (DStack (n::s)) | _ => NONE) else
 if (f = "halt") then (case ds of [] => SOME (DCode Halt) | _ => NONE) else
 if (f = "push") then (case ds of [DNat n;DCode k] => SOME (DCode (Push n k)) | _ => NONE) else
 if (f = "plus") then (case ds of [DCode k] => SOME (DCode (Plus k)) | _ => NONE) else
 if (f = "times") then (case ds of [DCode k] => SOME (DCode (Times k)) | _ => NONE) else
 if (f = "ok") then (case ds of [DStack s] => SOME (DOut (Ok s)) | _ => NONE) else
 if (f = "fault") then (case ds of [] => SOME (DOut Fault) | _ => NONE) else
 if (f = "nadd") then (case ds of [DNat x;DNat y] => SOME (DNat (nadd x y)) | _ => NONE) else
 if (f = "nmul") then (case ds of [DNat x;DNat y] => SOME (DNat (nmul x y)) | _ => NONE) else
 if (f = "eval") then (case ds of [DExpr e] => SOME (DNat (buriArithmetic$eval e)) | _ => NONE) else
 if (f = "compile") then (case ds of [DExpr e;DCode k] => SOME (DCode (buriArithmetic$compile e k)) | _ => NONE) else
 if (f = "run") then (case ds of [DCode k;DStack s] => SOME (DOut (buriArithmetic$run k s)) | _ => NONE) else
 NONE
End
val _ = type_abbrev ("environment", ``:string -> datum option``);
(* denotes implements the local list traversal in denote. *)
Definition denote_def:
 (denote rho t = (case var_of t of SOME (Symbol x) => rho x
 | SOME _ => NONE
 | NONE => (case t of Pair (Symbol f) args => (case denotes rho args of SOME ds => apply_fn f ds | NONE => NONE)
   | _ => NONE))) /\
 (denotes rho a = (case a of Nil => SOME []
 | Pair u r => (case (denote rho u,denotes rho r) of (SOME d,SOME ds) => SOME (d::ds) | (_,_) => NONE)
 | _ => NONE))
Termination
 WF_REL_TAC `measure (\x. case x of
   INL p => value_size (SND p)
 | INR q => value_size (SND q))` >>
 rw[] >> gvs[value_size_def]
End
Definition env_ok_def:
 env_ok rho ctx = !k s. r_get k ctx = found s ==>
 ?x d. k = Symbol x /\ rho x = SOME d /\ s = Symbol (sname d)
End
Definition valid_def:
 valid ctx l r = !rho. env_ok rho ctx ==> denote rho l <> NONE /\ denote rho l = denote rho r
End
Definition typed_def:
 typed ds sorts = (case (ds,sorts) of ([],Nil) => T
 | (d::ds,Pair s ss) => s = Symbol (sname d) /\ typed ds ss
 | (_,_) => F)
End
Definition keys_sym_def:
 keys_sym sub = !k t. r_get k sub = found t ==> ?x. k = Symbol x
End
Definition extend_def:
 extend rho sub = \x.
 (case tagged "found" (r_get (Symbol x) sub) of SOME t => denote rho t | NONE => rho x)
End
Definition spine_def:
 spine a b = (case (a,b) of (Pair _ x,Pair _ y) => spine x y
 | (Pair _ _,_) => F | (_,Pair _ _) => F
 | (x,y) => x = y)
End
Definition agree_def:
 agree ctx (rho1:environment) (rho2:environment) =
 !k s z. r_get k ctx = found s ==> k = Symbol z ==> rho1 z = rho2 z
End
Definition holds_def:
 holds rho vars l r = !rho'. env_ok rho' vars ==>
 (!x. r_get (Symbol x) vars = missing ==> rho' x = rho x) ==> denote rho' l = denote rho' r
End
Definition rules_true_def:
 rules_true rho rs = !n vars l r.
 r_rule n rs = L [sym "rule";vars;l;r] ==> keys_sym vars /\ holds rho vars l r
End
Definition table_true_def:
 table_true rho hs ls = (rules_true rho rules_value /\ rules_true rho hs /\ rules_true rho ls)
End
Definition entry_in_def:
 entry_in e rs = (case rs of Pair x rest => x = e \/ entry_in e rest | _ => F)
End
Definition pfind_def:
 pfind (z:string) (ps:(string # datum) list) = (case ps of [] => NONE | ((a,d)::ps) => if (z = a) then SOME d else pfind z ps)
End
Definition bs_of_def:
 bs_of ps = L (MAP (\p. L [Symbol (FST p);Symbol (sname (SND p))]) ps)
End
Definition names_of_def:
 names_of (ps:(string # datum) list) = L (MAP (\p. Symbol (FST p)) ps)
End
Definition expr_claim_def:
 expr_claim ctx x l r e = !rho. env_ok rho ctx ==> rho x = SOME (DExpr e) ==> denote rho l = denote rho r
End
Definition case_ok_def:
 case_ok ctx X l r ctor sorts = ?names bs.
 r_allsym names = T /\ r_uniq names = T /\ r_fresh names (r_keys ctx) = T /\
 r_zip names sorts = L [sym "zipped";bs] /\
 !rhob. env_ok rhob (r_app bs (r_remove X ctx)) ==> rules_true rhob (r_ihyps bs X (r_remove X ctx) l r) ==>
   denote rhob (r_subst l (one X (Pair ctor (r_vars names)))) = denote rhob (r_subst r (one X (Pair ctor (r_vars names))))
End
val goals = [
 ("r_sort_app", ``!f args ctx. var_of (Pair f args) = NONE ==>
 r_sort (Pair f args) ctx = (case sig_parts (r_sig f signature_value) of SOME (sorts,r) => if r_args args sorts ctx then found r else missing | NONE => missing)``),
 ("r_subst_app", ``!f args sub. var_of (Pair f args) = NONE ==>
 r_subst (Pair f args) sub = Pair f (r_substs args sub)``),
 ("r_replace_step", ``!t i is a b. r_replace t (Pair i is) a b = (case var_of t of SOME _ => mismatch
 | NONE => (case (t,i) of (Pair f args,Integer z) => if 0 <= z then r_rapp f (r_rarg args z is a b) else mismatch
   | (_,_) => mismatch))``),
 ("denote_app", ``!rho f args. var_of (Pair (Symbol f) args) = NONE ==>
 denote rho (Pair (Symbol f) args) = (case denotes rho args of SOME ds => apply_fn f ds | NONE => NONE)``),
 ("denote_atom", ``!rho t. (case t of Pair _ _ => F | _ => T) ==> denote rho t = NONE``),
 ("same_refl", ``!a. same a a = T``),
 ("same_symbol", ``!a s. same a (Symbol s) = T ==> a = Symbol s``),
 ("same_symbol_l", ``!a s. same (Symbol s) a = T ==> a = Symbol s``),
 ("same_nil", ``!a. same a Nil = T ==> a = Nil``),
 ("same_pair", ``!a b c. same a (Pair b c) = T ==>
 ?x y. a = Pair x y /\ same x b = T /\ same y c = T``),
 ("same_pair_l", ``!a b c. same (Pair b c) a = T ==>
 ?x y. a = Pair x y /\ same b x = T /\ same c y = T``),
 ("same_found", ``!a s. same a (found s) = T ==> ?t. a = found t /\ same t s = T``),
 ("is_sym_same", ``!a b. same a b = T ==> is_sym a = is_sym b``),
 ("var_of_same", ``!a b. same a b = T ==> (case (var_of a,var_of b) of (SOME x,SOME y) => same x y = T | (NONE,NONE) => T | (_,_) => F)``),
 ("same_denote", ``!a b rho. same a b = T ==>
 denote rho a = denote rho b /\ denotes rho a = denotes rho b``),
 ("signature_sound", ``!f sorts r. sig_parts (r_sig f signature_value) = SOME (sorts,r) ==>
 ?g. f = Symbol g /\ !ds. typed ds sorts ==> ?d. apply_fn g ds = SOME d /\ r = Symbol (sname d)``),
 ("sort_sound", ``!t ctx rho. env_ok rho ctx ==>
 (!s. r_sort t ctx = found s ==> ?d. denote rho t = SOME d /\ s = Symbol (sname d)) /\
 (!sorts. r_args t sorts ctx = T ==> ?ds. denotes rho t = SOME ds /\ typed ds sorts)``),
 ("sort_denotes", ``!t ctx rho s. env_ok rho ctx ==> r_sort t ctx = found s ==>
 ?d. denote rho t = SOME d /\ s = Symbol (sname d)``),
 ("tagged_found", ``!vv t. tagged "found" vv = SOME t ==> vv = found t``),
 ("subst_sound", ``!sub rho. keys_sym sub ==> !t.
 denote rho (r_subst t sub) = denote (extend rho sub) t /\
 denotes rho (r_substs t sub) = denotes (extend rho sub) t``),
 ("tagged_shape", ``!tag vv t. tagged tag vv = SOME t ==> vv = L [Symbol tag;t]``),
 ("tagged_L", ``!tag t. tagged tag (L [Symbol tag;t]) = SOME t``),
 ("spine_refl", ``!a. spine a a``),
 ("spine_var", ``!f a b. spine a b ==> var_of (Pair f a) = NONE ==> var_of (Pair f b) = NONE``),
 ("replace_sound", ``!path rho a b. denote rho a = denote rho b ==>
 !t t'. r_replace t path a b = L [Symbol "replaced";t'] ==> denote rho t = denote rho t'``),
 ("denote_agree", ``!t ctx rho1 rho2. agree ctx (rho1:environment) (rho2:environment) ==>
 (!s. r_sort t ctx = found s ==> denote rho1 t = denote rho2 t) /\
 (!sorts. r_args t sorts ctx = T ==> denotes rho1 t = denotes rho2 t)``),
 ("r_get_cases", ``!k xs. r_get k xs = missing \/ ?vv. r_get k xs = found vv``),
 ("substitution_env", ``!vars sub ctx rho. r_substitution vars sub ctx = T ==>
 keys_sym vars ==> env_ok rho ctx ==>
 env_ok (extend rho sub) vars /\ keys_sym sub /\
 (!x. r_get (Symbol x) vars = missing ==> extend rho sub x = rho x)``),
 ("instance_sound", ``!rho ref hs ls sub ctx a b. table_true rho hs ls ==> env_ok rho ctx ==>
 r_inst (r_resolve ref hs ls) sub ctx = L [sym "equation";a;b] ==> denote rho a = denote rho b``),
 ("rule_member", ``!rs n vars l r. r_rule n rs = L [sym "rule";vars;l;r] ==>
 ?m. entry_in (L [m;vars;l;r]) rs``),
 ("keys_sym_of", ``!vars. r_allsym (r_keys vars) = T ==> keys_sym vars``),
 ("rules_value_true", ``!rho. rules_true rho rules_value``),
 ("get_bs", ``!ps z. r_get (Symbol z) (bs_of ps) =
 (case pfind z ps of SOME d => found (Symbol (sname d)) | NONE => missing)``),
 ("get_bs_nonsym", ``!ps k. is_sym k = F ==> r_get k (bs_of ps) = missing``),
 ("get_app", ``!ps G k. r_get k (r_app (bs_of ps) G) =
 (case tagged "found" (r_get k (bs_of ps)) of SOME s => found s | NONE => r_get k G)``),
 ("ctx_keys", ``!ctx. r_ctxh ctx = T ==> keys_sym ctx``),
 ("mem_keys", ``!ctx k. r_mem k (r_keys ctx) = F ==> r_get k ctx = missing``),
 ("ctxh_remove", ``!ctx X. r_ctxh ctx = T ==> r_ctxh (r_remove X ctx) = T``),
 ("remove_get", ``!ctx x z. r_ctxh ctx = T ==> r_uniq (r_keys ctx) = T ==>
 r_get (Symbol z) (r_remove (Symbol x) ctx) = if (z = x) then missing else r_get (Symbol z) ctx``),
 ("remove_found", ``!ctx X k s. r_ctxh ctx = T ==> r_get k (r_remove X ctx) = found s ==>
 ?z. k = Symbol z``),
 ("ihyps_member", ``!ps X G l r h. entry_in h (r_ihyps (bs_of ps) X G l r) ==>
 ?a e. MEM (a,DExpr e) ps /\ h = L [Symbol a;G;r_subst l (one X (L [sym "v";Symbol a]));r_subst r (one X (L [sym "v";Symbol a]))]``),
 ("pfind_in", ``!ps a d. ALL_DISTINCT (MAP FST ps) ==> MEM (a,d) ps ==> pfind a ps = SOME d``),
 ("pfind_none", ``!ps z. ~ MEM z (MAP FST ps) ==> pfind z ps = NONE``),
 ("denote_v", ``!rho a. denote rho (Pair (Symbol "v") (Pair (Symbol a) Nil)) = rho a``),
 ("vars_denote", ``!ps rho. ALL_DISTINCT (MAP FST ps) ==>
 (!a d. MEM (a,d) ps ==> rho a = SOME d) ==>
 denotes rho (r_vars (names_of ps)) = SOME (MAP SND ps)``),
 ("one_get", ``!x z t. r_get (Symbol z) (one (Symbol x) t) =
 if (z = x) then found t else missing``),
 ("one_keys", ``!x t. keys_sym (one (Symbol x) t)``),
 ("branch_sound", ``!ctx x l r ctor ps e.
 r_ctx ctx = T ==> r_get (Symbol x) ctx = found (sym "expr") ==>
 (?s. r_sort l ctx = found s) ==> (?s. r_sort r ctx = found s) ==>
 ALL_DISTINCT (MAP FST ps) ==> (!a. MEM a (MAP FST ps) ==> r_get (Symbol a) ctx = missing) ==>
 apply_fn ctor (MAP SND ps) = SOME (DExpr e) ==>
 (!a e'. MEM (a,DExpr e') ps ==> expr_claim ctx x l r e') ==>
 (!rhob. env_ok rhob (r_app (bs_of ps) (r_remove (Symbol x) ctx)) ==>
   rules_true rhob (r_ihyps (bs_of ps) (Symbol x) (r_remove (Symbol x) ctx) l r) ==>
   denote rhob (r_subst l (one (Symbol x) (Pair (Symbol ctor) (r_vars (names_of ps))))) =
   denote rhob (r_subst r (one (Symbol x) (Pair (Symbol ctor) (r_vars (names_of ps)))))) ==>
 expr_claim ctx x l r e``),
 ("case_names1", ``!ctx X l r ctor s. case_ok ctx X l r ctor (L [s]) ==>
 ?a bs. bs = L [L [Symbol a;s]] /\ r_mem (Symbol a) (r_keys ctx) = F /\
 !rhob. env_ok rhob (r_app bs (r_remove X ctx)) ==> rules_true rhob (r_ihyps bs X (r_remove X ctx) l r) ==>
   denote rhob (r_subst l (one X (Pair ctor (r_vars (L [Symbol a]))))) = denote rhob (r_subst r (one X (Pair ctor (r_vars (L [Symbol a])))))``),
 ("case_names2", ``!ctx X l r ctor s t. case_ok ctx X l r ctor (L [s;t]) ==>
 ?a b bs. bs = L [L [Symbol a;s];L [Symbol b;t]] /\ (a = b) = F /\
 r_mem (Symbol a) (r_keys ctx) = F /\ r_mem (Symbol b) (r_keys ctx) = F /\
 !rhob. env_ok rhob (r_app bs (r_remove X ctx)) ==> rules_true rhob (r_ihyps bs X (r_remove X ctx) l r) ==>
   denote rhob (r_subst l (one X (Pair ctor (r_vars (L [Symbol a;Symbol b]))))) =
   denote rhob (r_subst r (one X (Pair ctor (r_vars (L [Symbol a;Symbol b])))))``),
 ("induction_sound", ``!ctx X l r.
 r_ctx ctx = T ==> r_get X ctx = found (sym "expr") ==>
 (?s. r_sort l ctx = found s) ==> (?s. r_sort r ctx = found s) ==>
 case_ok ctx X l r (sym "lit") (L [sym "nat"]) ==>
 case_ok ctx X l r (sym "add") (L [sym "expr";sym "expr"]) ==>
 case_ok ctx X l r (sym "mul") (L [sym "expr";sym "expr"]) ==>
 !rho. env_ok rho ctx ==> denote rho l = denote rho r``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionModel.EqualityInductionModel." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionModel.EqualityInductionModel." goals;
val _ = export_theory();

