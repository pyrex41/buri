open HolKernel Parse boolLib bossLib listTheory arithmeticTheory stringTheory optionTheory;
val _=new_theory "AtlasSource";
val _=numLib.prefer_num();
fun literalFile name path=let val f=BinIO.openIn path
 val bytes=BinIO.inputAll f before BinIO.closeIn f
 val t=stringSyntax.fromMLstring (Byte.bytesToString bytes)
 in Define ‘^(mk_var(name,type_of t)) = ^t’ end;
val fileDef=literalFile "shenFile" "check.shen";
val captureDef=literalFile "psFile" "checker.kl";
(* Only the verifier block. Its byte span is checked against a fresh extraction. *)
Definition block_def:
 block src = TAKE 1291 (DROP 437 src)
End
Datatype:
 tree = A string | L bool (tree list)
End
Definition flush_def:
 flush s xs = if s="" then xs else A s::xs
End
Definition scan_def:
 (scan c NONE=NONE) ∧
 (scan c (SOME (w,xs,stk))=
 if c = #" " ∨ c = #"\n" ∨ c = #"\t" ∨ c = #"\r" then SOME ("",flush w xs,stk)
 else if c = #")" ∨ c = #"]" then SOME ("",[],(c = #"]",flush w xs)::stk)
 else if c = #"(" ∨ c = #"[" then
 (case stk of []=>NONE | (b,z)::zs =>
   if (c = #"[")=b then SOME ("",L b (flush w xs)::z,zs) else NONE)
 else if c = #"\\" ∨ c = #"\"" then NONE
 else SOME (c::w,xs,stk))
End
Definition readS_def:
 readS bytes = case FOLDR scan (SOME ("",[],[])) bytes of
 SOME ("",xs,[])=>SOME xs | _=>NONE
End
Definition joinS_def:
 (joinS []="") ∧ (joinS (x::xs)=x ++ (if xs=[] then "" else " " ++ joinS xs))
End
Definition par_def:
 par xs="(" ++ joinS xs ++ ")"
End
Definition opS_def:
 opS f xs=par (f::xs)
End
Definition varS_def:
 varS (s:string) ⇔ s≠[] ∧ 65 ≤ ORD (HD s) ∧ ORD (HD s) ≤ 90
End
Definition lookupS_def:
 (lookupS [] x=NONE) ∧ (lookupS ((y,v)::ys) x=if x=y then SOME v else lookupS ys x)
End
Definition resolve_def:
 resolve env x = case lookupS env x of SOME v=>SOME v | NONE=>
 if varS x ∨ x="_" ∨ x="|" ∨ x="->" then NONE else SOME x
End
Definition conjoin_def:
 (conjoin f []="true") ∧ (conjoin f [x]=x) ∧
 (conjoin f (x::y::xs)=opS f [x;conjoin f (y::xs)])
End
Definition listS_def:
 (listS []="()") ∧ (listS (x::xs)=opS "cons" [x;listS xs])
End
