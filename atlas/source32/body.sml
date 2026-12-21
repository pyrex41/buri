Definition gatherS_def:
 (gatherS []=SOME []) ∧
 (gatherS (a::xs)=case (a,gatherS xs) of
  (SOME x,SOME ys)=>SOME (x::ys) | _=>NONE)
End
Definition applyS_def:
 applyS f xs =
 if f="cc.collect" ∨ f="cc.select" then
    FOLDL (λa x. par [a;x]) (opS "fn" [f]) xs
 else if f="and" ∨ f="or" then conjoin f xs else opS f xs
End
(* The only local binders in this block are one let, one eta expansion
   of hd and one exception parameter. Names are explicit alpha witnesses. *)
Definition rhsS_def:
 (rhsS 0 env t=NONE) ∧
 (rhsS (SUC n) env (A x)=resolve env x) ∧
 (rhsS (SUC n) env (L T xs)=
   case xs of [a;A "|";b]=>
     (case (rhsS n env a,rhsS n env b) of
      (SOME x,SOME y)=>SOME (opS "cons" [x;y]) | _=>NONE)
   | _=> OPTION_MAP listS (gatherS (MAP (rhsS n env) xs))) ∧
 (rhsS (SUC n) env (L F [])=NONE) ∧
 (rhsS (SUC n) env (L F (f::xs))=
   case f of A name=>
    if name="let" then (case xs of [A x;a;b]=>
       (case (rhsS n env a,rhsS n ((x,"W2200")::env) b) of
        (SOME v,SOME body)=>SOME (opS "let" ["W2200";v;body]) | _=>NONE)
       | _=>NONE)
    else if name="/." then (case xs of [A x;b]=>
       OPTION_MAP (λbody. opS "lambda" ["Z2202";body]) (rhsS n ((x,"Z2202")::env) b)
       | _=>NONE)
    else if name="fn" then (if xs=[A "hd"] then
       SOME (opS "lambda" ["Z2201";opS "hd" ["Z2201"]]) else NONE)
    else if varS name then NONE
    else OPTION_MAP (applyS name) (gatherS (MAP (rhsS n env) xs))
   | _=>NONE)
End
