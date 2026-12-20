open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory stringTheory buriNativeHelpersTheory
     buriEqualityInductionOracleTheory buriEqualityInductionModelTheory
     buriEqualityInductionBaseInputTheory buriEqualityInductionEquationsInputTheory
     buriEqualityInductionTheoryInputTheory buriEqualityInductionKernelInputTheory
     buriNativeTheory buriEqualityInductionSpecsTheory
     buriEqualityInductionKernelTheory buriEqualityInductionHelpersTheory;
val _ = new_theory "buriEqualityInductionDrivers";
val _ = numLib.prefer_num();
Definition kl_def:
 kl (s:string) = (case s of #"k" :: #"l" :: #":" :: _ => T | _ => F)
End

Definition calls_def:
 (calls (buriNative$Lit _) = []) /\
 (calls (buriNative$Var _) = []) /\
 (calls (buriNative$If c a b) = calls c ++ calls a ++ calls b) /\
 (calls (buriNative$Let _ a b) = calls a ++ calls b) /\
 (calls (buriNative$And a b) = calls a ++ calls b) /\
 (calls (buriNative$Or a b) = calls a ++ calls b) /\
 (calls (buriNative$Call s es) = s :: calls_many es) /\
 (calls_many [] = []) /\
 (calls_many (e::es) = calls e ++ calls_many es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => buriNative$expr_size e | INR es => buriNative$expr1_size es)` >>
 simp [DB.fetch "buriNative" "expr_size_def"]
End

Definition agree_def:
 agree (d1:string -> bool) (d2:string -> bool) e = EVERY (\s. d1 s = d2 s) (calls e)
End

Definition def_body_def:
 def_body s = buriNative$body (buriEqualityInductionSpecs$def_of s)
End

Definition def_params_def:
 def_params s = buriNative$params (buriEqualityInductionSpecs$def_of s)
End

Definition p_cb_def:
 p_cb = def_params "kl:buri.check-bundle"
End

Definition b_cb_def:
 b_cb = def_body "kl:buri.check-bundle"
End

Definition p_bundle_def:
 p_bundle = def_params "kl:buri.bundle-h"
End

Definition b_bundle_def:
 b_bundle = def_body "kl:buri.bundle-h"
End

Definition p_next_def:
 p_next = def_params "kl:buri.bundle-next"
End

Definition b_next_def:
 b_next = def_body "kl:buri.bundle-next"
End

Definition p_goal_def:
 p_goal = def_params "kl:buri.goal?"
End

Definition b_goal_def:
 b_goal = def_body "kl:buri.goal?"
End

Definition p_theorem_def:
 p_theorem = def_params "kl:buri.check-theorem"
End

Definition b_theorem_def:
 b_theorem = def_body "kl:buri.check-theorem"
End

Definition p_cases_def:
 p_cases = def_params "kl:buri.check-cases"
End

Definition b_cases_def:
 b_cases = def_body "kl:buri.check-cases"
End

Definition p_bound_def:
 p_bound = def_params "kl:buri.check-case-bound"
End

Definition b_bound_def:
 b_bound = def_body "kl:buri.check-case-bound"
End

Definition p_steps_def:
 p_steps = def_params "kl:buri.check-steps"
End

Definition b_steps_def:
 b_steps = def_body "kl:buri.check-steps"
End

Definition p_csr_def:
 p_csr = def_params "kl:buri.check-step-result"
End

Definition b_csr_def:
 b_csr = def_body "kl:buri.check-step-result"
End

Definition p_after_def:
 p_after = def_params "kl:buri.after-rewrite"
End

Definition b_after_def:
 b_after = def_body "kl:buri.after-rewrite"
End

Definition p_inst_def:
 p_inst = def_params "kl:buri.instantiate"
End

Definition b_inst_def:
 b_inst = def_body "kl:buri.instantiate"
End

Definition p_substn_def:
 p_substn = def_params "kl:buri.substitution?"
End

Definition b_substn_def:
 b_substn = def_body "kl:buri.substitution?"
End

Definition p_replace_def:
 p_replace = def_params "kl:buri.replace"
End

Definition b_replace_def:
 b_replace = def_body "kl:buri.replace"
End

Definition p_rarg_def:
 p_rarg = def_params "kl:buri.replace-arg"
End

Definition b_rarg_def:
 b_rarg = def_body "kl:buri.replace-arg"
End

Definition p_str_def:
 p_str = def_params "kl:str"
End

Definition b_str_def:
 b_str = def_body "kl:str"
End

Definition p_digits_def:
 p_digits = def_params "kl:buri.digits?"
End

Definition b_digits_def:
 b_digits = def_body "kl:buri.digits?"
End

Definition p_unsigned_def:
 p_unsigned = def_params "kl:buri.unsigned-spelling?"
End

Definition b_unsigned_def:
 b_unsigned = def_body "kl:buri.unsigned-spelling?"
End

Definition p_ispell_def:
 p_ispell = def_params "kl:buri.integer-spelling?"
End

Definition b_ispell_def:
 b_ispell = def_body "kl:buri.integer-spelling?"
End

Definition p_exact_def:
 p_exact = def_params "kl:buri.exact-integer?"
End

Definition b_exact_def:
 b_exact = def_body "kl:buri.exact-integer?"
End

Definition p_nat_def:
 p_nat = def_params "kl:buri.nat?"
End

Definition b_nat_def:
 b_nat = def_body "kl:buri.nat?"
End

Definition h_cb_def:
 h_cb = (case b_cb of buriNative$Call _ [h;_] => h | _ => buriNative$Lit buriNative$Nil)
End

Definition g_cb_def:
 g_cb = (case b_cb of buriNative$Call _ [_;g] => g | _ => buriNative$Lit buriNative$Nil)
End

Definition rep1_def:
 rep1 t p a b =
  case p of
    buriNative$Nil => if buriNative$same t a then buriNative$L [buriEqualityInductionModel$sym "replaced";b] else buriEqualityInductionModel$mismatch
  | buriNative$Pair i is => (case buriEqualityInductionModel$var_of t of
      SOME _ => buriEqualityInductionModel$mismatch
    | NONE => (case (t,i) of
        (buriNative$Pair f args,buriNative$Integer z) => if 0 <= z then buriEqualityInductionModel$r_rapp f (buriEqualityInductionModel$r_rarg args z is a b) else buriEqualityInductionModel$mismatch
      | _ => buriEqualityInductionModel$mismatch))
  | _ => buriEqualityInductionModel$mismatch
End

Definition rarg1_def:
 rarg1 args z is a b =
  case args of
    buriNative$Pair x xs => if 0 = z then buriEqualityInductionModel$r_head (buriEqualityInductionModel$r_replace x is a b) xs
                 else buriEqualityInductionModel$r_tail x (buriEqualityInductionModel$r_rarg xs (z-1) is a b)
  | _ => buriEqualityInductionModel$mismatch
End

Definition after1_def:
 after1 x r steps ctx hs ls n =
  case buriEqualityInductionModel$tagged "replaced" x of
    SOME l' => buriEqualityInductionKernel$r_steps l' r steps ctx hs ls (n-1)
  | NONE => buriEqualityInductionModel$rejected "rewrite-does-not-match"
End

Definition csr1_def:
 csr1 e path dir l r steps ctx hs ls n =
  case (buriEqualityInductionKernel$equation_parts e,buriEqualityInductionKernel$direction dir) of
    (SOME (a,b),SOME fwd) =>
      after1 (if fwd then buriEqualityInductionModel$r_replace l path a b else buriEqualityInductionModel$r_replace l path b a) r steps ctx hs ls n
  | _ => buriEqualityInductionModel$rejected "invalid-rule-instance"
End

Definition next1_def:
 next1 res name ctx l r rest ls n =
   if buriEqualityInductionKernel$is_checked res then buriEqualityInductionKernel$r_bundle rest (buriNative$Pair (buriNative$L [name;ctx;l;r]) ls) n else res
End

Definition bound1_def:
 bound1 z ctor ctors cases ns steps X ctx l r ls n =
  case buriEqualityInductionModel$tagged "zipped" z of
    SOME bs =>
      (let G = buriEqualityInductionModel$r_remove X ctx in
       let inst = buriEqualityInductionModel$one X (buriNative$Pair ctor (buriEqualityInductionModel$r_vars ns)) in
       let res = buriEqualityInductionKernel$r_steps (buriEqualityInductionModel$r_subst l inst) (buriEqualityInductionModel$r_subst r inst) steps
                         (buriEqualityInductionModel$r_app bs G) (buriEqualityInductionModel$r_ihyps bs X G l r) ls n in
       if buriEqualityInductionKernel$is_checked res then buriEqualityInductionKernel$r_cases ctors cases X ctx l r ls n else res)
  | NONE => buriEqualityInductionModel$rejected "constructor-arity"
End

Definition digit_texts_def:
 digit_texts = buriNative$L (MAP buriNative$Text ["0";"1";"2";"3";"4";"5";"6";"7";"8";"9"])
End

Definition alldig_def:
 (alldig [] = T) /\
 (alldig (c::s) = (buriEqualityInductionModel$r_mem (buriNative$Text [c]) digit_texts /\ alldig s))
End

Definition unsigned_def:
 unsigned s = (case s of [] => F | _ => alldig s)
End

Definition ispell_def:
 ispell s = (case s of [] => F | c::rest => if [c] = "-" then unsigned rest else unsigned s)
End

(* Decimal.uint and DecimalString.NilEmpty.string_of_uint retain all digits. *)
Datatype:
 decimal_uint = UIntNil
              | D0 decimal_uint
              | D1 decimal_uint
              | D2 decimal_uint
              | D3 decimal_uint
              | D4 decimal_uint
              | D5 decimal_uint
              | D6 decimal_uint
              | D7 decimal_uint
              | D8 decimal_uint
              | D9 decimal_uint
End

Definition string_of_uint_def:
 (string_of_uint UIntNil = "") /\
 (string_of_uint (D0 rest) = #"0" :: string_of_uint rest) /\
 (string_of_uint (D1 rest) = #"1" :: string_of_uint rest) /\
 (string_of_uint (D2 rest) = #"2" :: string_of_uint rest) /\
 (string_of_uint (D3 rest) = #"3" :: string_of_uint rest) /\
 (string_of_uint (D4 rest) = #"4" :: string_of_uint rest) /\
 (string_of_uint (D5 rest) = #"5" :: string_of_uint rest) /\
 (string_of_uint (D6 rest) = #"6" :: string_of_uint rest) /\
 (string_of_uint (D7 rest) = #"7" :: string_of_uint rest) /\
 (string_of_uint (D8 rest) = #"8" :: string_of_uint rest) /\
 (string_of_uint (D9 rest) = #"9" :: string_of_uint rest)
End

Definition hide_def:
 hide (e:buriNative$expr) = e
End

Definition lazify_def:
 (lazify (buriNative$Lit v) = buriNative$Lit v) /\
 (lazify (buriNative$Var s) = buriNative$Var s) /\
 (lazify (buriNative$If c a b) = buriNative$If (lazify c) (hide (lazify a)) (hide (lazify b))) /\
 (lazify (buriNative$Let s a b) = buriNative$Let s (lazify a) (hide (lazify b))) /\
 (lazify (buriNative$And a b) = buriNative$And (lazify a) (hide (lazify b))) /\
 (lazify (buriNative$Or a b) = buriNative$Or (lazify a) (hide (lazify b))) /\
 (lazify (buriNative$Call s es) = buriNative$Call s (lazify_args es)) /\
 (lazify_args [] = []) /\
 (lazify_args (e::es) = lazify e :: lazify_args es)
Termination
 WF_REL_TAC `measure (\z. case z of INL e => buriNative$expr_size e | INR es => buriNative$expr1_size es)` >>
 simp [DB.fetch "buriNative" "expr_size_def"]
End

val goals = [
("step_agree", ``!d1 d2 r e rho.
   agree d1 d2 e = T ==>
   buriEqualityInductionOracle$step d1 r rho e = buriEqualityInductionOracle$step d2 r rho e``),
 ("b_cb_guard", ``b_cb = Call "guard" [h_cb; g_cb]``),
 ("h_cb_handler", ``h_cb = Call "Z5963"
   [Call "else" [Call "list" [Lit (Symbol "rejected"); Lit (Symbol "malformed-evidence")]]]``),
 ("rep1_replace", ``!t p a b.
   rep1 t p a b = buriEqualityInductionModel$r_replace t p a b``),
("rarg1_rarg", ``!args z is a b.
    rarg1 args z is a b = buriEqualityInductionModel$r_rarg args z is a b``),
 ("alldig_uint", ``!d. alldig (string_of_uint d) = T``),
 ("spelling_ok", ``!z. (0:int) <= z ==> ispell (buriNative$spelling z) = T``),
 ("substring_all", ``!(s:string).
    TAKE (Num ((&(SUC (LENGTH s)):int) - 1)) (DROP 0 s) = s``),
("some_inj", ``!a b:buriNative$value. SOME a = SOME b ==> a = b``),
 ("body_cb", ``! $o.
   (!a b u. $o "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
   (!w u. $o "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
   (!i u. $o "kl:buri.nat?" [i] = SOME u ==> u = Boolean (case i of Integer z => 0 <= z | _ => F)) ==>
   (!u. $o "kl:buri.theory" [] = SOME u ==> u = theory_value) ==>
   (!b ls n u. $o "kl:buri.bundle-h" [b;ls;Integer n] = SOME u ==> u = r_bundle b ls n) ==>
   !theoryArg B N w. buriEqualityInductionOracle$step kl $o (arguments p_cb [theoryArg;B;N]) g_cb = SOME w ==> w = r_check_bundle theoryArg B N``),
 ("body_bundle", ``! $o.
   (!w u. $o "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
   (!w u. $o "kl:symbol?" [w] = SOME u ==> u = Boolean (is_sym w)) ==>
   (!xs u. $o "kl:buri.rev" [xs] = SOME u ==> u = r_revh xs Nil) ==>
   (!n rs u. $o "kl:buri.rule" [n;rs] = SOME u ==> u = r_rule n rs) ==>
   (!res name C l r rest ls n u. $o "kl:buri.bundle-next" [res;name;C;l;r;rest;ls;Integer n] = SOME u ==>
     u = next1 res name C l r rest ls n) ==>
   (!C l r u. $o "kl:buri.goal?" [C;l;r] = SOME u ==> u = Boolean (r_goal C l r)) ==>
   (!C l r p ls n u. $o "kl:buri.check-theorem" [C;l;r;p;ls;Integer n] = SOME u ==> u = r_theorem C l r p ls n) ==>
   !b ls n w. buriEqualityInductionOracle$step kl $o (arguments p_bundle [b;ls;Integer n]) b_bundle = SOME w ==> w = r_bundle b ls n``),
 ("body_next", ``! $o.
   (!b ls n u. $o "kl:buri.bundle-h" [b;ls;Integer n] = SOME u ==> u = r_bundle b ls n) ==>
   !res name C l r rest ls n w.
     buriEqualityInductionOracle$step kl $o (arguments p_next [res;name;C;l;r;rest;ls;Integer n]) b_next = SOME w ==> w = next1 res name C l r rest ls n``),
 ("body_goal", ``! $o.
   (!a b u. $o "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
   (!w u. $o "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
   (!w u. $o "kl:not" [w] = SOME u ==> u = Boolean (case w of Boolean F => T | _ => F)) ==>
   (!C u. $o "kl:buri.context?" [C] = SOME u ==> u = Boolean (r_ctx C)) ==>
   (!t C u. $o "kl:buri.sort" [t;C] = SOME u ==> u = r_sort t C) ==>
   !C l r w. buriEqualityInductionOracle$step kl $o (arguments p_goal [C;l;r]) b_goal = SOME w ==> w = Boolean (r_goal C l r)``),
 ("body_theorem", ``! $o.
   (!a b u. $o "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
   (!k xs u. $o "kl:buri.get" [k;xs] = SOME u ==> u = r_get k xs) ==>
   (!ctors cases X C l r ls n u. $o "kl:buri.check-cases" [ctors;cases;X;C;l;r;ls;Integer n] = SOME u ==>
     u = r_cases ctors cases X C l r ls n) ==>
   (!l r steps C hs ls n u. $o "kl:buri.check-steps" [l;r;steps;C;hs;ls;Integer n] = SOME u ==>
     u = r_steps l r steps C hs ls n) ==>
   !C l r p ls n w.
     buriEqualityInductionOracle$step kl $o (arguments p_theorem [C;l;r;p;ls;Integer n]) b_theorem = SOME w ==> w = r_theorem C l r p ls n``),
 ("body_cases", ``! $o.
   (!a b u. $o "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
   (!w u. $o "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
   (!xs u. $o "kl:buri.all-symbols?" [xs] = SOME u ==> u = Boolean (r_allsym xs)) ==>
   (!xs u. $o "kl:buri.unique?" [xs] = SOME u ==> u = Boolean (r_uniq xs)) ==>
   (!xs ys u. $o "kl:buri.fresh?" [xs;ys] = SOME u ==> u = Boolean (r_fresh xs ys)) ==>
   (!xs u. $o "kl:buri.keys" [xs] = SOME u ==> u = r_keys xs) ==>
   (!xs ys u. $o "kl:buri.zip" [xs;ys] = SOME u ==> u = r_zip xs ys) ==>
   (!z ctor ctors cases names steps X C l r ls n u.
     $o "kl:buri.check-case-bound" [z;ctor;ctors;cases;names;steps;X;C;l;r;ls;Integer n] = SOME u ==>
     u = bound1 z ctor ctors cases names steps X C l r ls n) ==>
   !ctors cases X C l r ls n w.
     buriEqualityInductionOracle$step kl $o (arguments p_cases [ctors;cases;X;C;l;r;ls;Integer n]) b_cases = SOME w ==> w = r_cases ctors cases X C l r ls n``),
 ("body_bound", ``! $o.
   (!k xs u. $o "kl:buri.remove" [k;xs] = SOME u ==> u = r_remove k xs) ==>
   (!xs ys u. $o "kl:buri.append" [xs;ys] = SOME u ==> u = r_app xs ys) ==>
   (!ns u. $o "kl:buri.variables" [ns] = SOME u ==> u = r_vars ns) ==>
   (!bs x g l r u. $o "kl:buri.induction-hyps" [bs;x;g;l;r] = SOME u ==> u = r_ihyps bs x g l r) ==>
   (!t sub u. $o "kl:buri.subst" [t;sub] = SOME u ==> u = r_subst t sub) ==>
   (!ctors cases X C l r ls n u. $o "kl:buri.check-cases" [ctors;cases;X;C;l;r;ls;Integer n] = SOME u ==>
     u = r_cases ctors cases X C l r ls n) ==>
   (!l r steps C hs ls n u. $o "kl:buri.check-steps" [l;r;steps;C;hs;ls;Integer n] = SOME u ==>
     u = r_steps l r steps C hs ls n) ==>
   !z ctor ctors cases names steps X C l r ls n w.
     buriEqualityInductionOracle$step kl $o (arguments p_bound [z;ctor;ctors;cases;names;steps;X;C;l;r;ls;Integer n]) b_bound = SOME w ==>
 w = bound1 z ctor ctors cases names steps X C l r ls n``),
("body_steps", ``!oracle_fn.
   (!a b u.
      oracle_fn "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
   (!ref hs ls u.
      oracle_fn "kl:buri.resolve" [ref;hs;ls] = SOME u ==> u = r_resolve ref hs ls) ==>
   (!e path dir l r steps C hs ls n u.
      oracle_fn "kl:buri.check-step-result" [e;path;dir;l;r;steps;C;hs;ls;Integer n] = SOME u ==> u = csr1 e path dir l r steps C hs ls n) ==>
   (!rl sub C u.
      oracle_fn "kl:buri.instantiate" [rl;sub;C] = SOME u ==> u = r_inst rl sub C) ==>
   !l r steps C hs ls n w.
     buriEqualityInductionOracle$step kl oracle_fn (arguments p_steps [l;r;steps;C;hs;ls;Integer n]) b_steps = SOME w ==> w = r_steps l r steps C hs ls n``),
 ("body_csr", ``!oracle_fn.
   (!x r steps C hs ls n u.
      oracle_fn "kl:buri.after-rewrite" [x;r;steps;C;hs;ls;Integer n] = SOME u ==> u = after1 x r steps C hs ls n) ==>
   (!t p a b u.
      oracle_fn "kl:buri.replace" [t;p;a;b] = SOME u ==> u = r_replace t p a b) ==>
   !e path dir l r steps C hs ls n w.
     buriEqualityInductionOracle$step kl oracle_fn (arguments p_csr [e;path;dir;l;r;steps;C;hs;ls;Integer n]) b_csr = SOME w ==> w = csr1 e path dir l r steps C hs ls n``),
 ("body_after", ``!oracle_fn.
   (!l r steps C hs ls n u.
      oracle_fn "kl:buri.check-steps" [l;r;steps;C;hs;ls;Integer n] = SOME u ==> u = r_steps l r steps C hs ls n) ==>
   !x r steps C hs ls n w.
     buriEqualityInductionOracle$step kl oracle_fn (arguments p_after [x;r;steps;C;hs;ls;Integer n]) b_after = SOME w ==> w = after1 x r steps C hs ls n``),
 ("body_inst", ``!oracle_fn.
   (!w u.
      oracle_fn "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
   (!t sub u.
      oracle_fn "kl:buri.subst" [t;sub] = SOME u ==> u = r_subst t sub) ==>
   (!vars sub C u.
      oracle_fn "kl:buri.substitution?" [vars;sub;C] = SOME u ==> u = Boolean (r_substitution vars sub C)) ==>
   !rl sub C w.
     buriEqualityInductionOracle$step kl oracle_fn (arguments p_inst [rl;sub;C]) b_inst = SOME w ==> w = r_inst rl sub C``),
("body_substn", ``!orc.
   (!a b u. orc "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
   (!w u. orc "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
   (!t C u. orc "kl:buri.sort" [t;C] = SOME u ==> u = r_sort t C) ==>
   (!vars sub C u. orc "kl:buri.substitution?" [vars;sub;C] = SOME u ==>
     u = Boolean (r_substitution vars sub C)) ==>
   !vars sub C w. buriEqualityInductionOracle$step kl orc (arguments p_substn [vars;sub;C]) b_substn = SOME w ==>
     w = Boolean (r_substitution vars sub C)``),
 ("body_replace", ``!orc.
   (!a b u. orc "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
   (!w u. orc "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
   (!i u. orc "kl:buri.nat?" [i] = SOME u ==>
     u = Boolean (case i of Integer z => (0:int) <= z | _ => F)) ==>
   (!f x u. orc "kl:buri.replace-app" [f;x] = SOME u ==> u = r_rapp f x) ==>
   (!args z is a b u. orc "kl:buri.replace-arg" [args;Integer z;is;a;b] = SOME u ==>
     u = r_rarg args z is a b) ==>
   !t p a b w. buriEqualityInductionOracle$step kl orc (arguments p_replace [t;p;a;b]) b_replace = SOME w ==>
     w = r_replace t p a b``),
 ("body_rarg", ``!orc.
   (!x ts u. orc "kl:buri.replace-head" [x;ts] = SOME u ==> u = r_head x ts) ==>
   (!t x u. orc "kl:buri.replace-tail" [t;x] = SOME u ==> u = r_tail t x) ==>
   (!t p a b u. orc "kl:buri.replace" [t;p;a;b] = SOME u ==> u = r_replace t p a b) ==>
   (!args z is a b u. orc "kl:buri.replace-arg" [args;Integer z;is;a;b] = SOME u ==>
     u = r_rarg args z is a b) ==>
   !args z is a b w. buriEqualityInductionOracle$step kl orc
     (arguments p_rarg [args;Integer z;is;a;b]) b_rarg = SOME w ==> w = r_rarg args z is a b``),
 ("body_str", ``!orc z w. buriEqualityInductionOracle$step kl orc (arguments p_str [Integer z]) b_str = SOME w ==>
   w = Text (spelling z)``),
("body_digits", ``!$o.
    (!w u. $o "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
    (!x ys u. $o "kl:buri.member?" [x;ys] = SOME u ==> u = Boolean (r_mem x ys)) ==>
    (!s u. $o "kl:buri.digits?" [Text s] = SOME u ==> u = Boolean (alldig s)) ==>
    !s w. buriEqualityInductionOracle$step kl $o (buriNative$arguments p_digits [Text s]) b_digits = SOME w ==>
      w = Boolean (alldig s)``),
 ("body_unsigned", ``!$o.
    (!a b u. $o "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
    (!w u. $o "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
    (!w u. $o "kl:not" [w] = SOME u ==> u = Boolean (case w of Boolean F => T | _ => F)) ==>
    (!w u. $o "kl:symbol?" [w] = SOME u ==> u = Boolean (is_sym w)) ==>
    (!i u. $o "kl:buri.nat?" [i] = SOME u ==> u = Boolean (case i of Integer z => 0 <= z | _ => F)) ==>
    (!u. $o "kl:buri.theory" [] = SOME u ==> u = theory_value) ==>
    (!xs u. $o "kl:buri.rev" [xs] = SOME u ==> u = r_revh xs Nil) ==>
    (!n rs u. $o "kl:buri.rule" [n;rs] = SOME u ==> u = r_rule n rs) ==>
    (!C u. $o "kl:buri.context?" [C] = SOME u ==> u = Boolean (r_ctx C)) ==>
    (!t C u. $o "kl:buri.sort" [t;C] = SOME u ==> u = r_sort t C) ==>
    (!k xs u. $o "kl:buri.get" [k;xs] = SOME u ==> u = r_get k xs) ==>
    (!xs u. $o "kl:buri.all-symbols?" [xs] = SOME u ==> u = Boolean (r_allsym xs)) ==>
    (!xs u. $o "kl:buri.unique?" [xs] = SOME u ==> u = Boolean (r_uniq xs)) ==>
    (!xs ys u. $o "kl:buri.fresh?" [xs;ys] = SOME u ==> u = Boolean (r_fresh xs ys)) ==>
    (!xs u. $o "kl:buri.keys" [xs] = SOME u ==> u = r_keys xs) ==>
    (!xs ys u. $o "kl:buri.zip" [xs;ys] = SOME u ==> u = r_zip xs ys) ==>
    (!k xs u. $o "kl:buri.remove" [k;xs] = SOME u ==> u = r_remove k xs) ==>
    (!xs ys u. $o "kl:buri.append" [xs;ys] = SOME u ==> u = r_app xs ys) ==>
    (!ns u. $o "kl:buri.variables" [ns] = SOME u ==> u = r_vars ns) ==>
    (!bs x g l r u. $o "kl:buri.induction-hyps" [bs;x;g;l;r] = SOME u ==> u = r_ihyps bs x g l r) ==>
    (!t sub u. $o "kl:buri.subst" [t;sub] = SOME u ==> u = r_subst t sub) ==>
    (!ref hs ls u. $o "kl:buri.resolve" [ref;hs;ls] = SOME u ==> u = r_resolve ref hs ls) ==>
    (!f x u. $o "kl:buri.replace-app" [f;x] = SOME u ==> u = r_rapp f x) ==>
    (!x ts u. $o "kl:buri.replace-head" [x;ts] = SOME u ==> u = r_head x ts) ==>
    (!t x u. $o "kl:buri.replace-tail" [t;x] = SOME u ==> u = r_tail t x) ==>
    (!b ls n u. $o "kl:buri.bundle-h" [b;ls;Integer n] = SOME u ==> u = r_bundle b ls n) ==>
    (!res name C l r rest ls n u. $o "kl:buri.bundle-next" [res;name;C;l;r;rest;ls;Integer n] = SOME u ==> u = next1 res name C l r rest ls n) ==>
    (!C l r u. $o "kl:buri.goal?" [C;l;r] = SOME u ==> u = Boolean (r_goal C l r)) ==>
    (!C l r p ls n u. $o "kl:buri.check-theorem" [C;l;r;p;ls;Integer n] = SOME u ==> u = r_theorem C l r p ls n) ==>
    (!ctors cases X C l r ls n u. $o "kl:buri.check-cases" [ctors;cases;X;C;l;r;ls;Integer n] = SOME u ==> u = r_cases ctors cases X C l r ls n) ==>
    (!z ctor ctors cases names steps X C l r ls n u. $o "kl:buri.check-case-bound" [z;ctor;ctors;cases;names;steps;X;C;l;r;ls;Integer n] = SOME u ==> u = bound1 z ctor ctors cases names steps X C l r ls n) ==>
    (!l r steps C hs ls n u. $o "kl:buri.check-steps" [l;r;steps;C;hs;ls;Integer n] = SOME u ==> u = r_steps l r steps C hs ls n) ==>
    (!e path dir l r steps C hs ls n u. $o "kl:buri.check-step-result" [e;path;dir;l;r;steps;C;hs;ls;Integer n] = SOME u ==> u = csr1 e path dir l r steps C hs ls n) ==>
    (!x r steps C hs ls n u. $o "kl:buri.after-rewrite" [x;r;steps;C;hs;ls;Integer n] = SOME u ==> u = after1 x r steps C hs ls n) ==>
    (!rl sub C u. $o "kl:buri.instantiate" [rl;sub;C] = SOME u ==> u = r_inst rl sub C) ==>
    (!vars sub C u. $o "kl:buri.substitution?" [vars;sub;C] = SOME u ==> u = Boolean (r_substitution vars sub C)) ==>
    (!t p a b u. $o "kl:buri.replace" [t;p;a;b] = SOME u ==> u = r_replace t p a b) ==>
    (!args z is a b u. $o "kl:buri.replace-arg" [args;Integer z;is;a;b] = SOME u ==> u = r_rarg args z is a b) ==>
    (!x ys u. $o "kl:buri.member?" [x;ys] = SOME u ==> u = Boolean (r_mem x ys)) ==>
    (!z u. $o "kl:str" [Integer z] = SOME u ==> u = Text (spelling z)) ==>
    (!s u. $o "kl:buri.digits?" [Text s] = SOME u ==> u = Boolean (alldig s)) ==>
    (!s u. $o "kl:buri.unsigned-spelling?" [Text s] = SOME u ==> u = Boolean (unsigned s)) ==>
    (!s u. $o "kl:buri.integer-spelling?" [Text s] = SOME u ==> u = Boolean (ispell s)) ==>
    (!z u. $o "kl:buri.exact-integer?" [Integer z] = SOME u ==> u = Boolean (ispell (spelling z))) ==>
    !s w. buriEqualityInductionOracle$step kl $o (buriNative$arguments p_unsigned [Text s]) b_unsigned = SOME w ==>
      w = Boolean (unsigned s)``),
 ("body_ispell", ``!$o.
    (!s u. $o "kl:buri.unsigned-spelling?" [Text s] = SOME u ==> u = Boolean (unsigned s)) ==>
    !s w. buriEqualityInductionOracle$step kl $o (buriNative$arguments p_ispell [Text s]) b_ispell = SOME w ==>
      w = Boolean (ispell s)``),
 ("body_exact", ``!$o.
    (!z u. $o "kl:str" [Integer z] = SOME u ==> u = Text (spelling z)) ==>
    (!s u. $o "kl:buri.integer-spelling?" [Text s] = SOME u ==> u = Boolean (ispell s)) ==>
    !z w. buriEqualityInductionOracle$step kl $o (buriNative$arguments p_exact [Integer z]) b_exact = SOME w ==>
      w = Boolean (ispell (spelling z))``),
 ("body_nat", ``!$o.
    (!a b u. $o "kl:=" [a;b] = SOME u ==> u = Boolean (same a b)) ==>
    (!w u. $o "kl:_scm.assert-boolean" [w] = SOME u ==> u = w) ==>
    (!w u. $o "kl:not" [w] = SOME u ==> u = Boolean (case w of Boolean F => T | _ => F)) ==>
    (!w u. $o "kl:symbol?" [w] = SOME u ==> u = Boolean (is_sym w)) ==>
    (!i u. $o "kl:buri.nat?" [i] = SOME u ==> u = Boolean (case i of Integer z => 0 <= z | _ => F)) ==>
    (!u. $o "kl:buri.theory" [] = SOME u ==> u = theory_value) ==>
    (!xs u. $o "kl:buri.rev" [xs] = SOME u ==> u = r_revh xs Nil) ==>
    (!n rs u. $o "kl:buri.rule" [n;rs] = SOME u ==> u = r_rule n rs) ==>
    (!C u. $o "kl:buri.context?" [C] = SOME u ==> u = Boolean (r_ctx C)) ==>
    (!t C u. $o "kl:buri.sort" [t;C] = SOME u ==> u = r_sort t C) ==>
    (!k xs u. $o "kl:buri.get" [k;xs] = SOME u ==> u = r_get k xs) ==>
    (!xs u. $o "kl:buri.all-symbols?" [xs] = SOME u ==> u = Boolean (r_allsym xs)) ==>
    (!xs u. $o "kl:buri.unique?" [xs] = SOME u ==> u = Boolean (r_uniq xs)) ==>
    (!xs ys u. $o "kl:buri.fresh?" [xs;ys] = SOME u ==> u = Boolean (r_fresh xs ys)) ==>
    (!xs u. $o "kl:buri.keys" [xs] = SOME u ==> u = r_keys xs) ==>
    (!xs ys u. $o "kl:buri.zip" [xs;ys] = SOME u ==> u = r_zip xs ys) ==>
    (!k xs u. $o "kl:buri.remove" [k;xs] = SOME u ==> u = r_remove k xs) ==>
    (!xs ys u. $o "kl:buri.append" [xs;ys] = SOME u ==> u = r_app xs ys) ==>
    (!ns u. $o "kl:buri.variables" [ns] = SOME u ==> u = r_vars ns) ==>
    (!bs x g l r u. $o "kl:buri.induction-hyps" [bs;x;g;l;r] = SOME u ==> u = r_ihyps bs x g l r) ==>
    (!t sub u. $o "kl:buri.subst" [t;sub] = SOME u ==> u = r_subst t sub) ==>
    (!ref hs ls u. $o "kl:buri.resolve" [ref;hs;ls] = SOME u ==> u = r_resolve ref hs ls) ==>
    (!f x u. $o "kl:buri.replace-app" [f;x] = SOME u ==> u = r_rapp f x) ==>
    (!x ts u. $o "kl:buri.replace-head" [x;ts] = SOME u ==> u = r_head x ts) ==>
    (!t x u. $o "kl:buri.replace-tail" [t;x] = SOME u ==> u = r_tail t x) ==>
    (!b ls n u. $o "kl:buri.bundle-h" [b;ls;Integer n] = SOME u ==> u = r_bundle b ls n) ==>
    (!res name C l r rest ls n u. $o "kl:buri.bundle-next" [res;name;C;l;r;rest;ls;Integer n] = SOME u ==> u = next1 res name C l r rest ls n) ==>
    (!C l r u. $o "kl:buri.goal?" [C;l;r] = SOME u ==> u = Boolean (r_goal C l r)) ==>
    (!C l r p ls n u. $o "kl:buri.check-theorem" [C;l;r;p;ls;Integer n] = SOME u ==> u = r_theorem C l r p ls n) ==>
    (!ctors cases X C l r ls n u. $o "kl:buri.check-cases" [ctors;cases;X;C;l;r;ls;Integer n] = SOME u ==> u = r_cases ctors cases X C l r ls n) ==>
    (!z ctor ctors cases names steps X C l r ls n u. $o "kl:buri.check-case-bound" [z;ctor;ctors;cases;names;steps;X;C;l;r;ls;Integer n] = SOME u ==> u = bound1 z ctor ctors cases names steps X C l r ls n) ==>
    (!l r steps C hs ls n u. $o "kl:buri.check-steps" [l;r;steps;C;hs;ls;Integer n] = SOME u ==> u = r_steps l r steps C hs ls n) ==>
    (!e path dir l r steps C hs ls n u. $o "kl:buri.check-step-result" [e;path;dir;l;r;steps;C;hs;ls;Integer n] = SOME u ==> u = csr1 e path dir l r steps C hs ls n) ==>
    (!x r steps C hs ls n u. $o "kl:buri.after-rewrite" [x;r;steps;C;hs;ls;Integer n] = SOME u ==> u = after1 x r steps C hs ls n) ==>
    (!rl sub C u. $o "kl:buri.instantiate" [rl;sub;C] = SOME u ==> u = r_inst rl sub C) ==>
    (!vars sub C u. $o "kl:buri.substitution?" [vars;sub;C] = SOME u ==> u = Boolean (r_substitution vars sub C)) ==>
    (!t p a b u. $o "kl:buri.replace" [t;p;a;b] = SOME u ==> u = r_replace t p a b) ==>
    (!args z is a b u. $o "kl:buri.replace-arg" [args;Integer z;is;a;b] = SOME u ==> u = r_rarg args z is a b) ==>
    (!x ys u. $o "kl:buri.member?" [x;ys] = SOME u ==> u = Boolean (r_mem x ys)) ==>
    (!z u. $o "kl:str" [Integer z] = SOME u ==> u = Text (spelling z)) ==>
    (!s u. $o "kl:buri.digits?" [Text s] = SOME u ==> u = Boolean (alldig s)) ==>
    (!s u. $o "kl:buri.unsigned-spelling?" [Text s] = SOME u ==> u = Boolean (unsigned s)) ==>
    (!s u. $o "kl:buri.integer-spelling?" [Text s] = SOME u ==> u = Boolean (ispell s)) ==>
    (!z u. $o "kl:buri.exact-integer?" [Integer z] = SOME u ==> u = Boolean (ispell (spelling z))) ==>
    !i w. buriEqualityInductionOracle$step kl $o (buriNative$arguments p_nat [i]) b_nat = SOME w ==>
      w = Boolean (case i of Integer z => z >= 0 /\ ispell (spelling z) | _ => F)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL EqualityInductionDrivers.EqualityInductionDrivers." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "EqualityInductionDrivers.EqualityInductionDrivers." goals;
val _ = export_theory();
