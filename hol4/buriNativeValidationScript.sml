open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     optionTheory stringTheory buriWireTheory buriNativeArithmeticTheory
     buriResolveTheory buriNormalizeTheory;
val _ = new_theory "buriNativeValidation";

Definition octet_def:
 octet (C8 a b c d e f g h) =
   (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
   (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0) +
   (if g then 64 else 0) + (if h then 128 else 0) : num
End
Definition ascii8_def:
 ascii8 c = C8 (ODD (ORD c)) (ODD (ORD c DIV 2)) (ODD (ORD c DIV 4))
    (ODD (ORD c DIV 8)) (ODD (ORD c DIV 16)) (ODD (ORD c DIV 32))
    (ODD (ORD c DIV 64)) (ODD (ORD c DIV 128))
End
Definition ws_def:
 (ws [] = WNil) /\ (ws (c::cs) = WCons (ascii8 c) (ws cs))
End
Definition digit_def:
 digit c = if 48 <= octet c /\ octet c <= 57 then SOME (&(octet c - 48):int) else NONE
End
Definition digits_def:
 (digits WNil acc = SOME acc) /\
 (digits (WCons c rest) acc = case digit c of
    SOME d => digits rest (10*acc+d) | NONE => NONE)
End
Definition parse_integer_def:
 (parse_integer WNil = NONE) /\
 (parse_integer (WCons c rest) =
    if octet c = 45 then
      if rest = WNil then NONE else OPTION_MAP (\z. -z) (digits rest 0)
    else digits (WCons c rest) 0)
End
Definition letter_def:
 letter c <=> (65 <= octet c /\ octet c <= 90) \/ (97 <= octet c /\ octet c <= 122)
End
Definition initial_def:
 initial c <=> letter c \/ octet c = 95
End
Definition subsequent_def:
 subsequent c <=> initial c \/ octet c = 46 \/ octet c = 45 \/ (48 <= octet c /\ octet c <= 57)
End
Definition name_tail_def:
 (name_tail WNil = T) /\ (name_tail (WCons c s) = (subsequent c /\ name_tail s))
End
Definition name_ok_def:
 (name_ok WNil = F) /\
 (name_ok (WCons c rest) = (initial c /\ name_tail rest /\
   ~MEM (WCons c rest) (MAP ws ["true";"false";"let";"let*";"lambda";"if";
      "cond";"and";"or";"trap-error";"freeze";"thaw";"defun"])))
End
Datatype:
 language = KLambda | Scheme
End
Datatype:
 task = Expr language datum | Bindings datum datum
End
Definition combine_def:
 combine (f:named -> named -> named) a b =
   case (a,b) of (SOME x,SOME y) => SOME (f x y) | _ => NONE
End
Definition unpack_def:
 (unpack 0 job = NONE) /\
 (unpack (SUC n) job =
   case job of
     Expr lang (Atom T text) => OPTION_MAP RNum (parse_integer text)
   | Expr lang (Atom F x) => if name_ok x then SOME (Name x) else NONE
   | Expr lang (Cons (Atom F oper) args) =>
      (case args of
         Cons (Atom F x) (Cons a (Cons b DNil)) =>
           if oper = ws "let" /\ lang = KLambda /\ name_ok x
           then combine (RLet x) (unpack n (Expr lang a)) (unpack n (Expr lang b))
           else NONE
       | Cons a (Cons b DNil) =>
           if oper = ws "let*" /\ lang = Scheme then unpack n (Bindings a b)
           else if oper = ws "let" /\ lang = Scheme then
             (case a of Cons (Cons (Atom F x) (Cons v DNil)) DNil =>
                if name_ok x then combine (RLet x) (unpack n (Expr lang v)) (unpack n (Expr lang b))
                else NONE
              | _ => NONE)
           else if oper = ws "+" then combine Plus (unpack n (Expr lang a)) (unpack n (Expr lang b))
           else if oper = ws "-" then combine Minus (unpack n (Expr lang a)) (unpack n (Expr lang b))
           else if oper = ws "*" then combine Times (unpack n (Expr lang a)) (unpack n (Expr lang b))
           else NONE
       | _ => NONE)
   | Bindings DNil body => unpack n (Expr Scheme body)
   | Bindings (Cons (Cons (Atom F x) (Cons a DNil)) rest) body =>
      if name_ok x then combine (RLet x) (unpack n (Expr Scheme a)) (unpack n (Bindings rest body))
      else NONE
   | _ => NONE)
End
Definition decode_expr_def:
 decode_expr fuel lang d = unpack fuel (Expr lang d)
End
Definition decode_bindings_def:
 decode_bindings fuel bindings body = unpack fuel (Bindings bindings body)
End
Definition decode_scope_def:
 (decode_scope DNil = SOME []) /\
 (decode_scope (Cons (Atom F x) rest) =
    if name_ok x then OPTION_MAP (CONS x) (decode_scope rest) else NONE) /\
 (decode_scope _ = NONE)
End
Datatype:
 entry = Entry wstr (wstr list) named named
End
Definition unique_names_def:
 (unique_names ([]:wstr list) = T) /\
 (unique_names (x::rest) = (if MEM x rest then F else unique_names rest))
End
Definition decode_record_def:
 decode_record fuel d =
   case d of Cons (Atom F name) (Cons inputs (Cons src (Cons dst DNil))) =>
    (case (decode_scope inputs,decode_expr fuel KLambda src,decode_expr fuel Scheme dst) of
       (SOME names,SOME a,SOME b) => if unique_names names then SOME (Entry name names a b) else NONE
     | _ => NONE)
   | _ => NONE
End
Definition kexpr_eq_dec_def:
 kexpr_eq_dec (a:kexpr) b = (a = b)
End
Definition agrees_def:
 agrees names a b =
   case (resolve names a,resolve names b) of
     (SOME x,SOME y) => arithmetic_eq_dec (normalize x) (normalize y)
   | _ => F
End
Definition entry_sound_def:
 entry_sound (Entry l ns a b) <=> !env. meaning env a = meaning env b
End
Definition check_record_def:
 check_record fuel raw = case decode_record fuel raw of
    SOME (Entry l ns a b) => if agrees ns a b then SOME (Entry l ns a b) else NONE
  | NONE => NONE
End
Definition check_records_def:
 (check_records fuel DNil = SOME []) /\
 (check_records fuel (Cons h t) =
   case (check_record fuel h,check_records fuel t) of
     (SOME e,SOME es) => SOME (e::es) | _ => NONE) /\
 (check_records fuel _ = NONE)
End
Definition list_data_def:
 (list_data [] = DNil) /\ (list_data (d::ds) = Cons d (list_data ds))
End
Definition capture_records_def:
 capture_records raw = case raw of Cons (Atom F p) (Cons records DNil) =>
   if p = ws "buri-native-1" then SOME records else NONE
 | _ => NONE
End
Definition check_capture_def:
 check_capture fuel bits = case decode_text bits of
   SOME raw => (case capture_records raw of
      SOME records => OPTION_MAP (\es. (raw,es)) (check_records fuel records)
    | NONE => NONE)
 | NONE => NONE
End
Definition count_ok_def:
 count_ok fuel bits count = case check_capture fuel bits of
   SOME (_,es) => LENGTH es = count | NONE => F
End
val obligations = [
 ("octet_ascii8", ``!c. octet (ascii8 c) = ORD c``),
 ("ascii8_octet", ``!b. ascii8 (CHR (octet b)) = b``),
 ("ws_injective", ``!s t. ws s = ws t <=> s = t``),
 ("kexpr_eq_dec", ``!a b. (kexpr_eq_dec a b ==> a = b) /\ (~kexpr_eq_dec a b ==> a <> b)``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_OBLIGATION NativeValidation." ^ id ^ " UNKNOWN\n")
  else raise Fail id) obligations
val goals = [
 ("unique_names_sound", ``!names. unique_names names ==> ALL_DISTINCT names``),
 ("kexpr_eq_dec", “!a b. (kexpr_eq_dec a b ==> a = b) /\ (~kexpr_eq_dec a b ==> a <> b)”),
 ("agrees_sound", ``!names a b. agrees names a b ==> !env. meaning env a = meaning env b``),
 ("check_record_sound", ``!fuel raw e. check_record fuel raw = SOME e ==> entry_sound e``),
 ("check_records_exact", ``!fuel raw es. check_records fuel raw = SOME es ==>
    ?ds. raw = list_data ds /\ LIST_REL (\d e. check_record fuel d = SOME e) ds es``),
 ("check_records_sound", ``!fuel raw es. check_records fuel raw = SOME es ==> EVERY entry_sound es``),
 ("check_capture_sound", ``!fuel bits raw es. check_capture fuel bits = SOME (raw,es) ==>
    capture raw = bits /\ EVERY entry_sound es``),
 ("capture_records_shape", ``!raw records. capture_records raw = SOME records ==>
    raw = Cons (Atom F (ws "buri-native-1")) (Cons records DNil)``),
 ("check_capture_complete_record_coverage",
    ``!fuel bits raw es. check_capture fuel bits = SOME (raw,es) ==>
      ?ds. raw = Cons (Atom F (ws "buri-native-1")) (Cons (list_data ds) DNil) /\
           LIST_REL (\d e. check_record fuel d = SOME e) ds es``),
 ("checked_count_sound", ``!fuel bits count. count_ok fuel bits count ==>
    ?raw es. check_capture fuel bits = SOME (raw,es) /\ LENGTH es = count /\
             capture raw = bits /\ EVERY entry_sound es``),
 ("checked_count_coverage", ``!fuel bits count. count_ok fuel bits count ==>
    ?raw es ds. check_capture fuel bits = SOME (raw,es) /\ LENGTH es = count /\
       raw = Cons (Atom F (ws "buri-native-1")) (Cons (list_data ds) DNil) /\
       LIST_REL (\d e. check_record fuel d = SOME e) ds es``)]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL NativeValidation.NativeValidation." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "NativeValidation.NativeValidation." goals;
val _ = export_theory();
