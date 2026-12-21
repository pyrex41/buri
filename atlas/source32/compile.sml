(* An empty guard denotes a catch-all. Never discard an unparsed clause. *)
Definition clausesS_def:
 (clausesS 0 args ts=NONE) ∧
 (clausesS (SUC n) args []=SOME []) ∧
 (clausesS (SUC n) args (t::ts)=
  let k=LENGTH args in
  case DROP k (t::ts) of
    A "->"::body::rest=>
    (case patterns (SUC n) [] (TAKE k (t::ts)) args of
       SOME (env,checks,eqs)=>
       (case (rhsS (SUC n) env body,clausesS n args rest) of
        (SOME v,SOME cs)=>SOME ((conjoin "and" (checks++eqs),v)::cs)
        | _=>NONE)
     | _=>NONE)
  | _=>NONE)
End
Definition finishS_def:
 finishS name cs =
 case cs of [("true",v)]=>v
 | _=> let full=if FST (LAST cs)="true" then cs
                else cs++[("true",opS "shen.f-error" [name])]
       in opS "cond" (MAP (λ(g,e). par [g;e]) full)
End
Definition defS_def:
 (defS n args (L F (A "define"::A name::ts)) =
   case clausesS n args ts of
    SOME (c::cs)=>SOME (opS "defun" [name;par args;finishS name (c::cs)])
    | _=>NONE) ∧
 (defS n args _=NONE)
End
(* Formal names are the alpha witness. No patterns, tests, calls, or
   source-variable substitutions are supplied by the witness. *)
Definition formalsS_def:
 formalsS = [["V2098"];["V2109";"V2110"];["V2122";"V2123"];
  ["V2135";"V2136"];["V2145";"V2146";"V2147"];["V2148"];
  ["V2155";"V2156"];["V2180";"V2181";"V2182";"V2183";"V2184";"V2185";"V2186"];
  ["V2194"];["V2195";"V2196";"V2197";"V2198";"V2199"]]
End
Definition atomsS_def:
 (atomsS 0 t=NONE) ∧
 (atomsS (SUC n) (A x)=SOME [x]) ∧
 (atomsS (SUC n) (L b ts)=OPTION_MAP FLAT (gatherS (MAP (atomsS n) ts)))
End
Definition freshS_def:
 freshS bytes =
 let names=FLAT formalsS ++ ["W2200";"Z2201";"Z2202"] in
 case OPTION_BIND (readS bytes) (λts. atomsS (SUC (LENGTH bytes)) (L F ts)) of
 NONE=>F | SOME toks=>ALL_DISTINCT names ∧ EVERY (λs. ¬MEM s toks) names
End
Definition compileS_def:
 compileS bytes =
 case readS bytes of NONE=>NONE | SOME ts=>
 if LENGTH ts=LENGTH formalsS ∧ freshS bytes then
   OPTION_MAP (λds. par ds ++ "\n")
    (gatherS (MAP (λ(args,t). defS (SUC (LENGTH bytes)) args t) (ZIP(formalsS,ts))))
 else NONE
End
