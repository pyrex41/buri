(* The output triple separates structural tests from repeated-variable tests.
   An access is only made after the corresponding cons? succeeds. *)
Definition matchS_def:
 (matchS 0 env p x=NONE) ∧
 (matchS (SUC n) env (A s) x =
   if s="_" then SOME (env,[],[])
   else if varS s then
     SOME ((s,x)::env,[],case lookupS env s of
       NONE=>[] | SOME old=>[opS "=" [old;x]])
   else if s="|" ∨ s="->" then NONE
   else SOME (env,[opS "=" [s;x]],[])) ∧
 (matchS (SUC n) env (L F ps) x=NONE) ∧
 (matchS (SUC n) env (L T []) x=SOME (env,[opS "=" ["()";x]],[])) ∧
 (matchS (SUC n) env (L T (p::ps)) x =
   case matchS n env p (opS "hd" [x]) of NONE=>NONE | SOME (e,a,b)=>
   case matchS n e (case ps of [A "|";q]=>q | _=>L T ps) (opS "tl" [x]) of
   NONE=>NONE | SOME (d,c,g)=>SOME (d,opS "cons?" [x]::(a++c),b++g))
End
Definition patterns_def:
 (patterns n env [] []=SOME (env,[],[])) ∧
 (patterns n env (p::ps) (x::xs)=
   case matchS n env p x of NONE=>NONE | SOME (e,a,b)=>
   case patterns n e ps xs of NONE=>NONE | SOME (d,c,g)=>SOME (d,a++c,b++g)) ∧
 (patterns n env _ _=NONE)
End
