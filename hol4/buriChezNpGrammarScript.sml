open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory pairTheory buriChezNpReaderTheory;
val _ = new_theory "buriChezNpGrammar";

Type tspec = “:string # string list # sexp option”
Type alt = “:sexp # sexp option”
Type ntspec = “:string # string list # alt list”

Datatype:
 grammar = <| g_entry : string; g_terminals : tspec list;
              g_nonterminals : ntspec list |>
End

Definition mkGrammar_def:
 mkGrammar e ts nts = <|g_entry := e; g_terminals := ts; g_nonterminals := nts|>
End

Definition atoms_def:
 atoms xs = FOLDR (λx acc. case (x,acc) of
   (Atom a,SOME r) => SOME (a::r) | _ => NONE) (SOME []) xs
End

Definition parse_terms_def:
 (parse_terms [] = SOME ([]:tspec list)) ∧
 (parse_terms (x::xs) =
   case x of
     Lst [Atom t; Lst ms] =>
       (case xs of
          Atom "=>"::h::rest =>
            (case (atoms ms,parse_terms rest) of
               (SOME ns,SOME r) => SOME ((t,ns,SOME h)::r)
             | _ => NONE)
        | _ => (case (atoms ms,parse_terms xs) of
                  (SOME ns,SOME r) => SOME ((t,ns,NONE)::r)
                | _ => NONE))
   | _ => NONE)
End

Definition is_arrow_def:
 is_arrow x = (x = Atom "=>" ∨ x = Atom "->")
End

Definition parse_alts_def:
 (parse_alts [] = SOME ([]:alt list)) ∧
 (parse_alts (a::xs) =
   if is_arrow a then NONE else
   case xs of
     Atom "=>"::p::rest => OPTION_MAP (CONS (a,SOME p)) (parse_alts rest)
   | _ => if (case a of Lst (h::t) => is_arrow h | _ => F) then NONE
          else OPTION_MAP (CONS (a,NONE)) (parse_alts xs))
End

Datatype:
 langdef = <| ld_name : string; ld_base : string option;
              ld_entry : string option; ld_terms : sexp list;
              ld_nts : (string # string list # sexp list) list |>
End

Definition mkLangdef_def:
 mkLangdef name b e ts nts = <|ld_name := name; ld_base := b;
   ld_entry := e; ld_terms := ts; ld_nts := nts|>
End

Definition parse_clauses_def:
 (parse_clauses [] base entry terms nts = SOME (base,entry,terms,REVERSE nts)) ∧
 (parse_clauses (x::rest) base entry terms nts =
    case x of
      Lst [Atom "nongenerative-id";_] => parse_clauses rest base entry terms nts
    | Lst [Atom "extends";Atom b] =>
        if base = NONE then parse_clauses rest (SOME b) entry terms nts else NONE
    | Lst [Atom "entry";Atom e] =>
        if entry = NONE then parse_clauses rest base (SOME e) terms nts else NONE
    | Lst (Atom "terminals"::ts) => parse_clauses rest base entry (terms ++ ts) nts
    | Lst (Atom nt::Lst ms::a::alts) =>
        (case atoms ms of
           SOME ns => parse_clauses rest base entry terms ((nt,ns,a::alts)::nts)
         | NONE => NONE)
    | _ => NONE)
End

Definition langdef_of_def:
 langdef_of x =
   case x of
     Lst (Atom "define-language"::Atom name::cs) =>
       (case parse_clauses cs NONE NONE [] [] of
          SOME (b,e,ts,nts) => SOME (mkLangdef name b e ts nts)
        | NONE => NONE)
   | _ => NONE
End

Definition tspec_eqb_def:
 tspec_eqb ((t,m,h):tspec) ((u,n,k):tspec) = (t = u ∧ m = n)
End
Definition alt_eqb_def:
 alt_eqb (a:alt) (b:alt) = sexp_eqb (FST a) (FST b)
End

Definition remove_first_def:
 (remove_first (eqb:'a -> 'a -> bool) x [] = NONE) ∧
 (remove_first eqb x (y::r) =
   if eqb x y then SOME r else OPTION_MAP (CONS y) (remove_first eqb x r))
End
Definition freshen_def:
 (freshen eqb [] rem = if rem = [] then SOME [] else NONE) ∧
 (freshen eqb (obj::r) rem =
   case remove_first eqb obj rem of
     SOME rem' => freshen eqb r rem'
   | NONE => OPTION_MAP (CONS obj) (freshen eqb r rem))
End
Definition add_objs_def:
 (add_objs (eqb:'a -> 'a -> bool) os [] = SOME os) ∧
 (add_objs eqb os (a::r) =
   if EXISTS (eqb a) os then NONE else add_objs eqb (a::os) r)
End

Definition split_groups_def:
 (split_groups [] = SOME ([],[])) ∧
 (split_groups (x::r) =
   case x of
     Lst (Atom "+"::xs) => OPTION_MAP (λ(p,m). (xs ++ p,m)) (split_groups r)
   | Lst (Atom "-"::xs) => OPTION_MAP (λ(p,m). (p,xs ++ m)) (split_groups r)
   | _ => NONE)
End

Definition partition_nts_def:
 (partition_nts [] (plus:ntspec list) (minus:ntspec list) = SOME (plus,minus)) ∧
 (partition_nts ((nm,ms,gs)::r) plus minus =
   case split_groups gs of
     NONE => NONE
   | SOME (p,m) =>
       (case (parse_alts p,parse_alts m) of
          (SOME ap,SOME am) => partition_nts r
            (if ap = [] then plus else (nm,ms,ap)::plus)
            (if am = [] then minus else (nm,ms,am)::minus)
        | _ => NONE))
End

Definition take_named_def:
 (take_named nm ([]:ntspec list) = NONE) ∧
 (take_named nm (x::r) =
   if FST x = nm then SOME (x,r)
   else OPTION_MAP (λ(y,r'). (y,x::r')) (take_named nm r))
End

Definition freshen_nts_def:
 (freshen_nts [] minus = if minus = [] then SOME [] else NONE) ∧
 (freshen_nts ((nm,ms,alts)::r) minus =
   case take_named nm minus of
     NONE => OPTION_MAP (CONS (nm,ms,alts)) (freshen_nts r minus)
   | SOME ((_,ms',rem),minus') =>
       (case freshen alt_eqb alts rem of
          SOME [] => freshen_nts r minus'
        | SOME kept => OPTION_MAP (CONS (nm,ms',kept)) (freshen_nts r minus')
        | NONE => NONE))
End
Definition add_nts_def:
 (add_nts [] plus = SOME plus) ∧
 (add_nts ((nm,ms,alts)::r) plus =
   case take_named nm plus of
     NONE => OPTION_MAP (CONS (nm,ms,alts)) (add_nts r plus)
   | SOME ((_,ms',adds),plus') =>
       (case add_objs alt_eqb alts adds of
          SOME alts' => OPTION_MAP (CONS (nm,ms',alts')) (add_nts r plus')
        | NONE => NONE))
End
Definition fresh_nts_def:
 fresh_nts nts = FOLDR (λ(nm,ms,a) acc.
   case (parse_alts a,acc) of
     (SOME a',SOME r) => SOME ((nm,ms,a')::r)
   | _ => NONE) (SOME ([]:ntspec list)) nts
End
Definition lookup_lang_def:
 (lookup_lang nm ([]:(string # grammar) list) = NONE) ∧
 (lookup_lang nm ((n,g)::r) = if n = nm then SOME g else lookup_lang nm r)
End

Definition resolve_one_def:
 resolve_one env d =
   case d.ld_base of
     NONE =>
       (case (parse_terms d.ld_terms,fresh_nts d.ld_nts) of
          (SOME ts,SOME nts) =>
            let entry = (case (d.ld_entry,nts) of
                           (SOME e,_) => SOME e
                         | (NONE,(n,_,_)::_) => SOME n
                         | _ => NONE)
            in OPTION_MAP (λe. mkGrammar e ts nts) entry
        | _ => NONE)
   | SOME b =>
       (case lookup_lang b env of
          NONE => NONE
        | SOME bg =>
            let entry = (case d.ld_entry of SOME e => e | NONE => bg.g_entry)
            in case split_groups d.ld_terms of
                 NONE => NONE
               | SOME (tp,tm) =>
                   (case (parse_terms tp,parse_terms tm) of
                      (SOME tplus,SOME tminus) =>
                        (case freshen tspec_eqb bg.g_terminals tminus of
                           NONE => NONE
                         | SOME ts1 =>
                             (case (add_objs tspec_eqb ts1 tplus,
                                    partition_nts d.ld_nts [] []) of
                                (SOME ts2,SOME (plus,minus)) =>
                                  (case freshen_nts bg.g_nonterminals minus of
                                     NONE => NONE
                                   | SOME nts1 =>
                                       OPTION_MAP (mkGrammar entry ts2)
                                         (add_nts nts1 plus))
                              | _ => NONE))
                    | _ => NONE))
End

Definition resolve_all_acc_def:
 (resolve_all_acc env [] = SOME (REVERSE env)) ∧
 (resolve_all_acc env (d::r) =
   case resolve_one env d of
     SOME g => resolve_all_acc ((d.ld_name,g)::env) r
   | NONE => NONE)
End
Definition resolve_all_def:
 resolve_all ds = resolve_all_acc [] ds
End

Definition define_language_marker_def:
 define_language_marker = "(define-language "
End
Definition occurrences_from_def:
 (occurrences_from i (pat:string) [] = []) ∧
 (occurrences_from i pat (c::r) =
   if TAKE (LENGTH pat) (c::r) = pat then i::occurrences_from (SUC i) pat r
   else occurrences_from (SUC i) pat r)
End
Definition occurrences_def:
 occurrences pat s = occurrences_from 0 pat s
End

Definition read_forms_def:
 (read_forms src [] = SOME []) ∧
 (read_forms src ((start,len)::r) =
   let text = TAKE len (DROP start src) in
   if TAKE (LENGTH define_language_marker) text = define_language_marker then
     case read_exactly text of
       NONE => NONE
     | SOME x =>
         (case (langdef_of x,read_forms src r) of
            (SOME d,SOME ds) => SOME (d::ds)
          | _ => NONE)
   else NONE)
End
Definition spans_complete_def:
 spans_complete src (spans:(num # num) list) =
   (MAP FST spans = occurrences define_language_marker src)
End
Definition grammars_of_source_def:
 grammars_of_source src spans =
   if spans_complete src spans then
     case read_forms src spans of SOME ds => resolve_all ds | NONE => NONE
   else NONE
End

val _ = export_theory();
