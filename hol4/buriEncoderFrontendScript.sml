open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     stringTheory optionTheory buriWireTheory buriNativeValidationTheory
     buriEncoderTheory buriEncoderNamesTheory;
val _ = new_theory "buriEncoderFrontend";
Datatype:
 node = FNil | FSym wstr | FNum num | FText wstr | FPair node node
End
Definition small_nat_def:
 small_nat s = case parse_integer s of
   SOME z => if 0 <= z /\ z <= 256 then SOME (Num z) else NONE
 | NONE => NONE
End
Definition byte_string_def:
 (byte_string DNil = SOME WNil) /\
 (byte_string (Cons (Atom T s) rest) =
    case (small_nat s,byte_string rest) of
      (SOME k,SOME tail) => if k < 256 then SOME (WCons (buriNativeValidation$ascii8 (CHR k)) tail) else NONE
    | _ => NONE) /\
 (byte_string _ = NONE)
End
Definition untag_def:
 (untag 0 d = NONE) /\
 (untag (SUC n) d =
   case d of Cons (Atom F k) args =>
     (case args of
       DNil => if k = buriEncoder$ws "nil" then SOME FNil else NONE
     | Cons a DNil =>
       if k = buriEncoder$ws "text" then OPTION_MAP FText (byte_string a)
       else (case a of
         Atom F s => if k = buriEncoder$ws "sym" then SOME (FSym s) else NONE
       | Atom T s => if k = buriEncoder$ws "num" then OPTION_MAP FNum (small_nat s) else NONE
       | _ => NONE)
     | Cons a (Cons b DNil) =>
       if k = buriEncoder$ws "pair" then
        (case (untag n a,untag n b) of (SOME x,SOME y) => SOME (FPair x y) | _ => NONE)
       else NONE
     | _ => NONE)
   | _ => NONE)
End
Definition elements_def:
 (elements FNil = SOME []) /\
 (elements (FPair a b) = OPTION_MAP (CONS a) (elements b)) /\
 (elements _ = NONE)
End
Definition variable_tail_def:
 (variable_tail WNil = T) /\
 (variable_tail (WCons c s) =
    ((letter c \/ buriNativeValidation$octet c = 95 \/
      (48 <= buriNativeValidation$octet c /\ buriNativeValidation$octet c <= 57)) /\ variable_tail s))
End
Definition variable_ok_def:
 (variable_ok WNil = F) /\
 (variable_ok (WCons c s) = (65 <= buriNativeValidation$octet c /\
    buriNativeValidation$octet c <= 90 /\ variable_tail s))
End
Definition variable_def:
 variable x = if variable_ok x then SOME (NVariable x) else NONE
End
Definition unused_def:
 unused = NLiteral (ENumber 0)
End
Definition unary_var_def:
 unary_var p x = OPTION_MAP (\v. NPrimitive p v unused) (variable x)
End
Definition binary_def:
 binary (f:named -> named -> named) a b =
    case (a,b) of (SOME x,SOME y) => SOME (f x y) | _ => NONE
End
Definition unary_name_def:
 unary_name s x =
   if s = buriEncoder$ws "tlstr" then unary_var Tail x else
   if s = buriEncoder$ws "cons?" then unary_var IsPair x else
   if s = buriEncoder$ws "hd" then unary_var Head x else
   if s = buriEncoder$ws "tl" then unary_var Rest x else
   if s = buriEncoder$ws "buri.exact-integer?" then unary_var IsNumber x else
   if s = buriEncoder$ws "symbol?" then unary_var IsSymbol x else
   if s = buriEncoder$ws "str" then unary_var Spelling x else NONE
End
Definition decode_one_def:
 decode_one recd s a =
   if s = buriEncoder$ws "simple-error" then
     (case a of FText t => SOME (NError t) | _ => NONE)
   else if s = buriEncoder$ws "floor" then
     (case elements a of SOME [FSym q;FSym x;FNum 2] =>
       if q = buriEncoder$ws "/" then unary_var Half x else NONE | _ => NONE)
   else if s = buriEncoder$ws "string->n" then
     (case elements a of SOME [FSym q;FSym x;FNum 0] =>
       if q = buriEncoder$ws "pos" then unary_var Code x else NONE | _ => NONE)
   else if s = function_name EStr then binary (NInvoke EStr) (recd a) (SOME unused)
   else if s = function_name EDatum then binary (NInvoke EDatum) (recd a) (SOME unused)
   else case a of FSym x => unary_name s x | _ => NONE
End
Definition decode_two_def:
 decode_two recd s a b =
   if s = buriEncoder$ws "cn" then binary (NPrimitive Cat) (recd a) (recd b)
   else if s = function_name EByte then binary (NInvoke EByte) (recd a) (recd b)
   else if s = buriEncoder$ws "and" then
     (case (elements a,elements b) of
       (SOME [FSym l;FSym x;FNum 0],SOME [FSym h;FSym y;FNum 256]) =>
        if l = buriEncoder$ws ">=" /\ h = buriEncoder$ws "<" /\ x = y then unary_var ByteRange x else NONE
      | _ => NONE)
   else case a of FSym x =>
     (if s = buriEncoder$ws "-" /\ b = FNum 1 then unary_var Prev x
      else if s <> buriEncoder$ws "=" then NONE
      else case b of FNum 0 => unary_var Zero x | FText WNil => unary_var Empty x
        | FNil => unary_var IsNil x
        | _ => (case elements b of SOME [FSym q;FSym y;FNum 2] =>
            if q = buriEncoder$ws "*" then binary (NPrimitive Even) (variable x) (variable y)
            else NONE | _ => NONE))
   | _ => NONE
End
Definition frontend_decode_def:
 (frontend_decode 0 d = NONE) /\
 (frontend_decode (SUC n) d =
   case d of FText s => SOME (NLiteral (EText s))
   | FNum k => SOME (NLiteral (ENumber k))
   | FSym s => variable s
   | _ => case elements d of
      SOME [FSym s;a] => decode_one (frontend_decode n) s a
    | SOME [FSym s;a;b] => decode_two (frontend_decode n) s a b
    | SOME [FSym s;c;a;b] =>
       if s = buriEncoder$ws "if" then
         (case (frontend_decode n c,frontend_decode n a,frontend_decode n b) of
           (SOME x,SOME y,SOME z) => SOME (NBranch x y z) | _ => NONE)
       else (case c of FSym x =>
         if s = buriEncoder$ws "let" /\ variable_ok x then
           binary (NBind x) (frontend_decode n a) (frontend_decode n b) else NONE
         | _ => NONE)
    | _ => NONE)
End
Definition params_def:
 params f d = case elements d of
   SOME [FSym x;FSym y] =>
     if f = EByte /\ variable_ok x /\ variable_ok y /\ x <> y then SOME [x;y] else NONE
 | SOME [FSym x] => if f <> EByte /\ variable_ok x then SOME [x] else NONE
 | _ => NONE
End
Definition decode_definition_def:
 decode_definition fuel f d = case elements d of
   SOME [FSym k;FSym name;args;tm] =>
    if k = buriEncoder$ws "defun" /\ name = function_name f then
      (case (params f args,frontend_decode fuel tm) of
        (SOME ns,SOME e) => SOME (NDefn ns e) | _ => NONE)
    else NONE
 | _ => NONE
End
Definition datum_eq_dec_def:
 datum_eq_dec (a:datum) b <=> a = b
End
Definition value_eq_dec_def:
 value_eq_dec (a:evalue) b <=> a = b
End
Definition expr_eq_dec_def:
 expr_eq_dec (a:expr) b <=> a = b
End
Definition definition_ok_def:
 definition_ok f d = case nresolve (nparams d) (nexpression d) of
   SOME e => expr_eq_dec e (encbody f) | NONE => F
End
Definition assemble_def:
 assemble (a:ndefinition) b c f = case f of EByte => a | EStr => b | EDatum => c
End
Definition check_program_def:
 check_program fuel root = case elements root of
   SOME [a;b;c] =>
    (case (decode_definition fuel EByte a,decode_definition fuel EStr b,
           decode_definition fuel EDatum c) of
      (SOME da,SOME db,SOME dc) =>
       if definition_ok EByte da /\ definition_ok EStr db /\ definition_ok EDatum dc
       then SOME (assemble da db dc) else NONE
     | _ => NONE)
 | _ => NONE
End
Definition complete_program_def:
 complete_program fuel root prog <=>
   ?a b c da db dc. elements root = SOME [a;b;c] /\
   decode_definition fuel EByte a = SOME da /\
   decode_definition fuel EStr b = SOME db /\
   decode_definition fuel EDatum c = SOME dc /\ prog = assemble da db dc
End
Definition capture_program_def:
 capture_program fuel raw = case raw of
   Cons (Atom F profile) (Cons tagged DNil) =>
    if profile = buriEncoder$ws "buri-encoder-kl-1" then
     (case untag fuel tagged of SOME root => check_program fuel root | NONE => NONE)
    else NONE
 | _ => NONE
End
Definition frontend_check_capture_def:
 frontend_check_capture fuel bits = case decode_text bits of
   SOME raw => OPTION_MAP (\prog. (raw,prog)) (capture_program fuel raw)
 | NONE => NONE
End
Definition accepted_def:
 accepted fuel bits = IS_SOME (frontend_check_capture fuel bits)
End
Definition capture_coverage_def:
 capture_coverage fuel raw prog <=>
  ?tagged root. raw = Cons (Atom F (buriEncoder$ws "buri-encoder-kl-1")) (Cons tagged DNil) /\
     untag fuel tagged = SOME root /\ complete_program fuel root prog
End

val obligations = [
 ("datum_eq_dec", ``!a b. (datum_eq_dec a b ==> a = b) /\ (~datum_eq_dec a b ==> a <> b)``),
 ("value_eq_dec", ``!a b. (value_eq_dec a b ==> a = b) /\ (~value_eq_dec a b ==> a <> b)``),
 ("expr_eq_dec", ``!a b. (expr_eq_dec a b ==> a = b) /\ (~expr_eq_dec a b ==> a <> b)``)];
val goals = [
 ("definition_ok_sound", ``!f d. definition_ok f d ==>
    nresolve (nparams d) (nexpression d) = SOME (encbody f)``),
 ("check_program_sound", ``!fuel root prog. check_program fuel root = SOME prog ==> nprogram_resolves prog``),
 ("check_program_coverage", ``!fuel root prog. check_program fuel root = SOME prog ==> complete_program fuel root prog``),
 ("capture_program_sound", ``!fuel raw prog. capture_program fuel raw = SOME prog ==> nprogram_resolves prog``),
 ("capture_program_coverage", ``!fuel raw prog. capture_program fuel raw = SOME prog ==> capture_coverage fuel raw prog``),
 ("check_capture_coverage", ``!fuel bits raw prog. frontend_check_capture fuel bits = SOME (raw,prog) ==>
    capture_coverage fuel raw prog``),
 ("check_capture_sound", ``!fuel bits raw prog. frontend_check_capture fuel bits = SOME (raw,prog) ==>
    capture raw = bits /\ nprogram_resolves prog``),
 ("accepted_sound", ``!fuel bits. accepted fuel bits = T ==>
    ?raw prog. frontend_check_capture fuel bits = SOME (raw,prog) /\ capture raw = bits /\ nprogram_resolves prog``),
 ("accepted_execution", ``!fuel bits. accepted fuel bits = T ==>
    ?raw prog. frontend_check_capture fuel bits = SOME (raw,prog) /\ capture_coverage fuel raw prog /\
    (!f x y n. neval n prog (narguments (nparams (prog f)) x y) (nexpression (prog f)) =
       buriEncoder$eval n [x;y] (encbody f)) /\
    (!d. ?n. neval n prog (narguments (nparams (prog EDatum)) (EData d) (ENumber 0))
       (nexpression (prog EDatum)) = Returned (EText (capture d))) /\
    (!d n v. neval n prog (narguments (nparams (prog EDatum)) (EData d) (ENumber 0))
       (nexpression (prog EDatum)) = Returned v ==> v = EText (capture d))``)
];
fun register kind (id,tm) =
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_" ^ kind ^ " EncoderFrontend.EncoderFrontend." ^ id ^ " UNKNOWN\n")
  else raise Fail id;
val _ = List.app (register "GOAL") obligations;
val _ = List.app (register "GOAL") goals;
val _ = buriTerm.emit "EncoderFrontend.EncoderFrontend." (obligations @ goals);
val _ = export_theory ();
