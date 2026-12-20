open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriChezNpReaderTheory;
val _ = new_theory "buriChezNpCore";

(* Printed L4 and L4.5. The printer omits info fields. *)
Datatype:
 cexpr = CVar string | CPrim sexp | CQuote sexp | CCall cexpr (cexpr list)
       | CIf cexpr cexpr cexpr | CSeq cexpr cexpr
       | CLam ((string list # cexpr) list)
       | CLet ((string # cexpr) list) cexpr
       | CLetrec ((string # (string list # cexpr) list) list) cexpr
End
Definition cexpr_eq_dec_def:
 cexpr_eq_dec (x:cexpr) y = (x = y)
End
Definition all_digits_def:
 all_digits s = EVERY is_digit s
End
Definition uvar_suffix_def:
 (uvar_suffix [] = F) /\
 (uvar_suffix (c::r) = ((is c 46 /\ r <> "" /\ all_digits r) \/ uvar_suffix r))
End
Definition is_uvar_atom_def:
 is_uvar_atom x =
   case x of Atom a => (if uvar_suffix a then SOME a else NONE) | _ => NONE
End
Definition is_primref_def:
 is_primref x = case x of Rec (Atom a::_) => TAKE 8 a = "primref." | _ => F
End
Definition nat_of_atom_def:
 nat_of_atom x = case x of
   Atom a => (if a <> "" /\ all_digits a then SOME (digits_nat a) else NONE)
 | _ => NONE
End

(* Factor the local list traversals out of denote. *)
Definition traverse_opt_def:
 (traverse_opt f [] = SOME []) /\
 (traverse_opt f (x::xs) = case (f x,traverse_opt f xs) of
    (SOME y,SOME ys) => SOME (y::ys) | _ => NONE)
End
Definition uvars_def:
 uvars xs = traverse_opt is_uvar_atom xs
End
Definition l4_keyword_def:
 l4_keyword a = MEM a
    ["case-lambda"; "quote"; "if"; "begin"; "letrec"; "let"; "foreign";
     "fcallable"; "profile"; "pariah"; "set!"; "moi"; "seq"; "call"; "mvcall"; "mvlet";
     "label"; "loop"; "foreign-call"; "attachment-set"; "attachment-get";
     "attachment-consume"; "continuation-get"; "continuation-set"]
End
Definition dclause_def:
 dclause d c = case c of
   Lst [Atom "clause"; Lst xs; n; body] =>
    (case (uvars xs,nat_of_atom n,d body) of
       (SOME ps,SOME k,SOME b) => (if k = LENGTH ps then SOME (ps,b) else NONE)
     | _ => NONE)
 | _ => NONE
End
Definition dlam_def:
 dlam d x = case x of
   Lst (Atom "case-lambda"::cs) => traverse_opt (dclause d) cs
 | _ => NONE
End
Definition dbinding_def:
 dbinding d x = case x of
   Lst [v;e] => (case (is_uvar_atom v,d e) of
     (SOME a,SOME c) => SOME (a,c) | _ => NONE)
 | _ => NONE
End
Definition dbegin_def:
 (dbegin d [] = NONE) /\
 (dbegin d (y::ys) = if ys = [] then d y else
   case (d y,dbegin d ys) of
     (SOME a,SOME b) => SOME (CSeq a b) | _ => NONE)
End
Definition dapp_def:
 dapp d g args = case (d g,traverse_opt d args) of
    (SOME h,SOME xs) => SOME (CCall h xs) | _ => NONE
End
Definition denote_step_def:
 denote_step mrv d x = case x of
   Atom a => OPTION_MAP CVar (is_uvar_atom x)
 | Rec rs => (if is_primref x then SOME (CPrim x) else NONE)
 | Lst (Atom kw::rest) =>
   (if kw = "quote" then (case rest of [z] => SOME (CQuote z) | _ => NONE)
    else if kw = "case-lambda" then OPTION_MAP CLam (traverse_opt (dclause d) rest)
    else if kw = "if" then
      (case rest of [a;b;c] => (case (d a,d b,d c) of
        (SOME u,SOME v,SOME z) => SOME (CIf u v z) | _ => NONE) | _ => NONE)
    else if kw = "begin" then (case rest of _::_::_ => dbegin d rest | _ => NONE)
    else if kw = "let" then
      (case rest of [Lst bs;body] =>
        (case (traverse_opt (dbinding d) bs,d body) of
           (SOME b,SOME c) => SOME (CLet b c) | _ => NONE) | _ => NONE)
    else if kw = "letrec" then
      (case rest of [Lst bs;body] =>
        (case (traverse_opt (dbinding (dlam d)) bs,d body) of
           (SOME b,SOME c) => SOME (CLetrec b c) | _ => NONE) | _ => NONE)
    else if kw = "call" then
      (if mrv then (case rest of Atom "#f"::g::args => dapp d g args | _ => NONE)
       else NONE)
    else if l4_keyword kw \/ mrv then NONE else dapp d (Atom kw) rest)
 | Lst (g::args) => (if mrv then NONE else dapp d g args)
 | _ => NONE
End
Definition denote_def:
 (denote mrv 0 x = NONE) /\
 (denote mrv (SUC f) x = denote_step mrv (denote mrv f) x)
End
Definition denote_fuel_def:
 denote_fuel = 256
End
Definition denote_program_def:
 denote_program mrv x = case expand_graph x of
   SOME y => (case y of Lst (Atom "case-lambda"::_) => denote mrv denote_fuel y
             | _ => NONE)
 | NONE => NONE
End
Datatype:
 value = VDatum sexp | VPrim sexp | VClo ((string list # cexpr) list) (frame list) ;
 frame = FVal string value | FRec ((string # (string list # cexpr) list) list)
End

Definition lookup_def:
 (lookup x [] = NONE) /\
 (lookup x (FVal y v::r) = if x = y then SOME v else lookup x r) /\
 (lookup x (FRec bs::r) =
   case FIND (\b. x = FST b) bs of
     SOME (_,cls) => SOME (VClo cls (FRec bs::r)) | NONE => lookup x r)
End
Definition bind_def:
 (bind [] vs (env:frame list) = if vs = [] then SOME env else NONE) /\
 (bind (x::xr) vs env = case vs of
   [] => NONE | v::vr => bind xr vr (FVal x v::env))
End
Definition select_def:
 select (cls:(string list # cexpr) list) n = FIND (\p. LENGTH (FST p) = n) cls
End
Definition is_perm_of_def:
 is_perm_of k ords = (LENGTH ords = k /\ EVERY (\i. i < k) ords /\ ALL_DISTINCT ords)
End
Definition place_def:
 (place i (v:value) [] = []) /\
 (place 0 v (s::r) = SOME v::r) /\
 (place (SUC j) v (s::r) = s::place j v r)
End
Definition all_some_def:
 all_some (xs:value option list) = traverse_opt I xs
End
Definition eval_in_order_def:
 (eval_in_order (ev:cexpr -> 'a -> (value # 'a) option) [] es slots w = SOME (slots,w)) /\
 (eval_in_order ev (i::r) es slots w =
   if i < LENGTH es then
     (case ev (EL i es) w of
       SOME (v,u) => eval_in_order ev r es (place i v slots) u
     | NONE => NONE)
   else NONE)
End
Definition eval_binds_def:
 (eval_binds (ev:cexpr -> 'a -> (value # 'a) option) [] w = SOME ([],w)) /\
 (eval_binds ev ((x:string,ex)::r) w =
    case ev ex w of
      SOME (v,u) => OPTION_MAP (\(vs,z). ((x,v)::vs,z)) (eval_binds ev r u)
    | NONE => NONE)
End
Definition apply_value_def:
 apply_value (prim:sexp -> value list -> 'a -> (value # 'a) option)
    (ev_body:frame list -> cexpr -> 'a -> (value # 'a) option) vs w =
   case vs of
     VPrim p::args => prim p args w
   | VClo cls cenv::args =>
       (case select cls (LENGTH args) of
          SOME (ps,b) => (case bind ps args cenv of
             SOME env => ev_body env b w | NONE => NONE)
        | NONE => NONE)
   | _ => NONE
End
Definition call_with_def:
 call_with order (ev:cexpr -> 'a -> (value # 'a) option)
    (ap:value list -> 'a -> (value # 'a) option) g args w =
   let es = g::args; ords = order (LENGTH es) in
   if is_perm_of (LENGTH es) ords then
     (case eval_in_order ev ords es (MAP (\x. NONE) es) w of
        SOME (slots,u) => (case all_some slots of SOME vs => ap vs u | NONE => NONE)
      | NONE => NONE)
   else NONE
End

(* The policy orders applications only. Let RHSs run in printed order. *)
Definition eval_step_def:
 eval_step prim order truthy ev env e w =
   case e of
     CVar x => OPTION_MAP (\v. (v,w)) (lookup x env)
   | CPrim p => SOME (VPrim p,w)
   | CQuote d => SOME (VDatum d,w)
   | CLam cls => SOME (VClo cls env,w)
   | CIf a b c => (case ev env a w of
       SOME (v,u) => (if truthy v then ev env b u else ev env c u)
     | NONE => NONE)
   | CSeq a b => (case ev env a w of SOME (_,u) => ev env b u | NONE => NONE)
   | CLet bs body => (case eval_binds (ev env) bs w of
       SOME (vs,u) => ev (FOLDL (\acc p. FVal (FST p) (SND p)::acc) env vs) body u
     | NONE => NONE)
   | CLetrec bs body => ev (FRec bs::env) body w
   | CCall g args => call_with order (ev env) (apply_value prim ev) g args w
End
Definition eval_def:
 (eval prim order truthy 0 env e w = NONE) /\
 (eval prim order truthy (SUC f) env e w =
   eval_step prim order truthy (eval prim order truthy f) env e w)
End
Definition sem_def:
 sem mrv prim order truthy fuel x w =
   OPTION_MAP (\c. eval prim order truthy fuel [] (CCall c []) w) (denote_program mrv x)
End
Definition same_some_def:
 same_some oa ob = case (oa,ob) of
   (SOME a,SOME b) => cexpr_eq_dec a b | _ => F
End
Definition check_printed_identity_def:
 check_printed_identity input output = sexp_eqb input output
End

(* Expand Rocq's parsing-only check_recognize_mrvs notation in the goal. *)
val goals = [
 ("cexpr_eq_dec", “!a b. (cexpr_eq_dec a b ==> a = b) /\ (~cexpr_eq_dec a b ==> a <> b)”),

 ("same_denotation",
  ``!oa ob. same_some oa ob = T ==> ?c. oa = SOME c /\ ob = SOME c``),
 ("check_recognize_mrvs_sound",
  ``!input output.
     same_some (denote_program F input) (denote_program T output) = T ==>
     (?c. denote_program F input = SOME c /\ denote_program T output = SOME c) /\
     (!prim order truthy fuel (w:'a).
        sem F prim order truthy fuel input w = sem T prim order truthy fuel output w /\
        sem F prim order truthy fuel input w <> NONE)``),
 ("check_printed_identity_sound",
  ``!input output. check_printed_identity input output = T ==>
       !meaning:sexp -> 'a. meaning input = meaning output``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "same_denotation" orelse id = "cexpr_eq_dec" then 0 else 1)
 then print ("BURI_GOAL ChezNpCore." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezNpCore." goals;
val _ = export_theory();
