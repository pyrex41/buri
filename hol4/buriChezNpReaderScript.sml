open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory stringTheory;
val _ = new_theory "buriChezNpReader";

Datatype:
 sexp = Atom string | Str string | Lst (sexp list) | Dot (sexp list) sexp
      | Vec (sexp list) | Rec (sexp list) | Def num sexp | Ref num
End

Definition sexp_eq_dec_def:
 sexp_eq_dec (x:sexp) y = (x = y)
End
Definition sexp_eqb_def:
 sexp_eqb x y = (if sexp_eq_dec x y then T else F)
End
Definition chr_def:
 chr n = CHR (n MOD 256)
End
Definition is_def:
 is c n = (ORD c = n)
End
Definition is_space_def:
 is_space c = (is c 32 \/ is c 10 \/ is c 9 \/ is c 13 \/ is c 12)
End
Definition is_delim_def:
 is_delim c = (is_space c \/ is c 40 \/ is c 41 \/ is c 91 \/ is c 93 \/
               is c 34 \/ is c 59 \/ is c 39)
End
Definition is_digit_def:
 is_digit c = (48 <= ORD c /\ ORD c <= 57)
End
Definition skip_ws_def:
 (skip_ws [] = []) /\
 (skip_ws (c::r) = if is_space c then skip_ws r
                   else if is c 59 then skip_comment r else c::r) /\
 (skip_comment [] = []) /\
 (skip_comment (c::r) = if is c 10 then skip_ws r else skip_comment r)
End
Definition take_atom_def:
 (take_atom [] = ([],[])) /\
 (take_atom (c::r) = if is_delim c then ([],c::r)
                     else let (a,rest) = take_atom r in (c::a,rest))
End
Definition take_until_def:
 (take_until stop [] = NONE) /\
 (take_until stop (c::r) = if is c stop then SOME ([],r)
    else OPTION_MAP (\(a,rest). (c::a,rest)) (take_until stop r))
End
Definition take_string_def:
 (take_string [] = NONE) /\
 (take_string (c::r) =
    if is c 34 then SOME ([],r)
    else if is c 92 then
      (case r of [] => NONE
       | d::rs => OPTION_MAP (\(a,rest). (d::a,rest)) (take_string rs))
    else OPTION_MAP (\(a,rest). (c::a,rest)) (take_string r))
End
Definition take_digits_def:
 (take_digits [] = ([],[])) /\
 (take_digits (c::r) = if is_digit c then
    let (d,rest) = take_digits r in (c::d,rest)
    else ([],c::r))
End
Definition digits_nat_acc_def:
 (digits_nat_acc acc [] = acc) /\
 (digits_nat_acc acc (c::r) = digits_nat_acc (acc * 10 + (ORD c - 48)) r)
End
Definition digits_nat_def:
 digits_nat s = digits_nat_acc 0 s
End

(* As in Rocq the sequence result is a left-associated triple. *)
Definition read_one_def:
 (read_one 0 s = NONE) /\
 (read_one (SUC f) s =
   case skip_ws s of [] => NONE
   | c::r =>
     if is c 40 \/ is c 91 then
       (case read_seq f (if is c 40 then 41 else 93) T r of
          SOME ((xs,NONE),rest) => SOME (Lst xs,rest)
        | SOME ((xs,SOME t),rest) => SOME (Dot xs t,rest)
        | NONE => NONE)
     else if is c 41 \/ is c 93 then NONE
     else if is c 39 then
       OPTION_MAP (\(x,rest). (Lst [Atom "quote";x],rest)) (read_one f r)
     else if is c 34 then OPTION_MAP (\(a,rest). (Str a,rest)) (take_string r)
     else if is c 35 then
       (case r of [] => NONE
        | d::rs =>
          if is d 91 then
            (case read_seq f 93 F rs of
               SOME ((xs,NONE),rest) => SOME (Rec xs,rest) | _ => NONE)
          else if is d 40 then
            (case read_seq f 41 F rs of
               SOME ((xs,NONE),rest) => SOME (Vec xs,rest) | _ => NONE)
          else if is d 123 then
            OPTION_MAP (\(a,rest). (Atom ("#{" ++ a ++ "}"),rest)) (take_until 125 rs)
          else if is d 60 then
            OPTION_MAP (\(a,rest). (Atom ("#<" ++ a ++ ">"),rest)) (take_until 62 rs)
          else if is_digit d then
            let (ds,r3) = take_digits r in
            (case r3 of [] => NONE
             | h::r4 =>
               if is h 61 then
                 OPTION_MAP (\(x,rest). (Def (digits_nat ds) x,rest)) (read_one f r4)
               else if is h 35 then SOME (Ref (digits_nat ds),r4)
               else NONE)
          else let (a,rest) = take_atom rs in SOME (Atom (c::d::a),rest))
     else let (a,rest) = take_atom (c::r) in
          if a = [] then NONE else SOME (Atom a,rest)) /\
 (read_seq 0 close dots s = NONE) /\
 (read_seq (SUC f) close dots s =
   case skip_ws s of [] => NONE
   | c::r =>
     if is c close then SOME (([],NONE),r)
     else if dots /\ is c 46 /\ (case r of [] => F | d::_ => is_delim d) then
       (case read_one f r of NONE => NONE
        | SOME (t,rest) =>
          case skip_ws rest of [] => NONE
          | h::rs => if is h close then SOME (([],SOME t),rs) else NONE)
     else case read_one f (c::r) of NONE => NONE
          | SOME (x,rest) =>
            OPTION_MAP (\((xs,t),rs). ((x::xs,t),rs)) (read_seq f close dots rest))
Termination
 WF_REL_TAC `measure (\x. case x of INL p => FST p | INR q => FST q)` >> simp[]
End

Definition read_exactly_def:
 read_exactly s =
   case read_one (2 * LENGTH s + 2) s of NONE => NONE
   | SOME (x,rest) => if skip_ws rest = [] then SOME x else NONE
End
Definition string_of_rev_def:
 (string_of_rev (acc:string) [] = acc) /\
 (string_of_rev acc (c::r) = string_of_rev (c::acc) r)
End
Definition split_lines_acc_def:
 (split_lines_acc cur [] = [string_of_rev [] cur]) /\
 (split_lines_acc cur (c::r) =
   if is c 10 then string_of_rev [] cur :: split_lines_acc [] r
   else split_lines_acc (c::cur) r)
End
Definition split_lines_def:
 split_lines s = split_lines_acc [] s
End

Definition defs_def:
 (defs (Atom a) = []) /\ (defs (Str a) = []) /\ (defs (Ref n) = []) /\
 (defs (Def n y) = (n,y)::defs y) /\
 (defs (Lst xs) = defs_list xs) /\
 (defs (Vec xs) = defs_list xs) /\
 (defs (Rec xs) = defs_list xs) /\
 (defs (Dot xs t) = defs_list xs ++ defs t) /\
 (defs_list [] = []) /\
 (defs_list (y::ys) = defs y ++ defs_list ys)
End
Definition lookup_def_def:
 (lookup_def (n:num) ([]:(num # sexp) list) = NONE) /\
 (lookup_def n ((m,y)::r) = if n = m then SOME y else lookup_def n r)
End
Definition go_list_def:
 (go_list (g:sexp -> sexp option) [] = SOME []) /\
 (go_list g (y::ys) =
   case (g y,go_list g ys) of (SOME z,SOME zs) => SOME (z::zs) | _ => NONE)
End
Definition unshare_def:
 (unshare 0 ds x = NONE) /\
 (unshare (SUC f) ds x =
   case x of
     Def n y => unshare f ds y
   | Ref n => (case lookup_def n ds of SOME y => unshare f ds y | NONE => NONE)
   | Lst xs => OPTION_MAP Lst (go_list (unshare f ds) xs)
   | Vec xs => OPTION_MAP Vec (go_list (unshare f ds) xs)
   | Rec xs => OPTION_MAP Rec (go_list (unshare f ds) xs)
   | Dot xs t => (case (go_list (unshare f ds) xs,unshare f ds t) of
                    (SOME ys,SOME z) => SOME (Dot ys z) | _ => NONE)
   | _ => SOME x)
End
Definition expand_graph_def:
 expand_graph x = unshare 64 (defs x) x
End
val goals = [
 ("sexp_eq_dec", “!a b. (sexp_eq_dec a b ==> a = b) /\ (~sexp_eq_dec a b ==> a <> b)”),
("sexp_eqb_true", ``!x y. sexp_eqb x y = T ==> x = y``)];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ChezNpReader." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezNpReader." goals;
val _ = export_theory();
