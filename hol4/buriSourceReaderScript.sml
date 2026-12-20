open HolKernel Parse boolLib bossLib arithmeticTheory listTheory stringTheory
     optionTheory buriWireTheory buriEncoderTheory buriEncoderFrontendTheory
     buriEncoderSourceTheory;
val _ = new_theory "buriSourceReader";

Datatype:
 token = Open | Close | Square | EndSquare | RAtom wstr | Quoted wstr
End
Definition space_def:
 space c = (octet c = 32 \/ octet c = 10 \/ octet c = 13 \/ octet c = 9)
End
Definition delimiter_def:
 delimiter c = (space c \/ octet c = 40 \/ octet c = 41 \/
                octet c = 91 \/ octet c = 93 \/ octet c = 34)
End
Definition word_def:
 (word WNil = (WNil,WNil)) /\
 (word (WCons c cs) =
   if delimiter c then (WNil,WCons c cs)
   else let (a,b) = word cs in (WCons c a,b))
End
Definition quoted_def:
 (quoted WNil = NONE) /\
 (quoted (WCons c cs) =
   if octet c = 34 then SOME (WNil,cs)
   else case quoted cs of SOME (a,b) => SOME (WCons c a,b) | NONE => NONE)
End
Definition lex_def:
 (lex 0 s = NONE) /\
 (lex (SUC n) WNil = SOME []) /\
 (lex (SUC n) (WCons c cs) =
   if space c then lex n cs
   else if octet c = 40 then OPTION_MAP (CONS Open) (lex n cs)
   else if octet c = 41 then OPTION_MAP (CONS Close) (lex n cs)
   else if octet c = 91 then OPTION_MAP (CONS Square) (lex n cs)
   else if octet c = 93 then OPTION_MAP (CONS EndSquare) (lex n cs)
   else if octet c = 34 then
     (case quoted cs of SOME (a,b) => OPTION_MAP (CONS (Quoted a)) (lex n b)
                      | NONE => NONE)
   else let (a,b) = word (WCons c cs) in
     if a = WNil then NONE else OPTION_MAP (CONS (RAtom a)) (lex n b))
End
Definition atom_def:
 atom s = case small_nat s of SOME n => FNum n | NONE => FSym s
End
Definition one_def:
 (one 0 ts = NONE) /\
 (one (SUC n) ts =
   case ts of
     RAtom s::rest => SOME (atom s,rest)
   | Quoted s::rest => SOME (FText s,rest)
   | Open::rest => group n F rest
   | Square::rest => group n T rest
   | _ => NONE) /\
 (group 0 square ts = NONE) /\
 (group (SUC n) square ts =
   case ts of
     Close::rest => if square then NONE else SOME (FNil,rest)
   | EndSquare::rest => if square then SOME (FNil,rest) else NONE
   | _ => case one n ts of
            NONE => NONE
          | SOME (a,rest) => case group n square rest of
              SOME (b,tail) => SOME (FPair a b,tail)
            | NONE => NONE)
Termination
 WF_REL_TAC `measure (\x. case x of INL p => FST p | INR q => FST q)` >> simp[]
End
Definition all_def:
 (all fuel [] = SOME []) /\
 (all 0 (t::ts) = NONE) /\
 (all (SUC n) (t::ts) =
    case one n (t::ts) of SOME (a,rest) => OPTION_MAP (CONS a) (all n rest)
                        | NONE => NONE)
End
Definition read_def:
 read s = case lex (SUC (wlength s)) s of
   SOME ts => all (SUC (LENGTH ts)) ts | NONE => NONE
End

Definition reader_list_def:
 reader_list xs = FOLDR FPair FNil xs
End
Definition app_def:
 app name xs = reader_list (FSym name::xs)
End
Definition unary_def:
 unary name x = app name [x]
End
Definition binary_def:
 binary name x y = app name [x;y]
End
Definition unused_def:
 unused = FNum 0
End
Definition syntax_def:
 (syntax names (ELit v) =
   case v of EText s => FText s | ENumber n => FNum n
           | _ => FSym (ws "unsupported-literal")) /\
 (syntax names (EFail s) = unary (ws "simple-error") (FText s)) /\
 (syntax names (EVar i) =
   FSym (if i < LENGTH names then EL i names else ws "unbound")) /\
 (syntax names (EIf c a b) =
   app (ws "if") [syntax names c;syntax names a;syntax names b]) /\
 (syntax names (ELet a b) =
   app (ws "let") [FSym (ws "Local");syntax names a;syntax (ws "Local"::names) b]) /\
 (syntax names (ECall f a b) =
   app (function_name f)
    (if f = EByte then [syntax names a;syntax names b] else [syntax names a])) /\
 (syntax names (EOp oper x y) =
   let a = syntax names x; b = syntax names y in
   case oper of
     Cat => binary (ws "cn") a b
   | Zero => binary (ws "=") a (FNum 0)
   | Half => unary (ws "floor") (binary (ws "/") a (FNum 2))
   | Even => binary (ws "=") a (binary (ws "*") b (FNum 2))
   | Prev => binary (ws "-") a (FNum 1)
   | Empty => binary (ws "=") a (FText WNil)
   | Code => unary (ws "string->n") (binary (ws "pos") a (FNum 0))
   | Tail => unary (ws "tlstr") a
   | ByteRange => binary (ws "and") (binary (ws ">=") a (FNum 0))
                                    (binary (ws "<") a (FNum 256))
   | IsNil => binary (ws "=") a FNil
   | IsPair => unary (ws "cons?") a
   | Head => unary (ws "hd") a
   | Rest => unary (ws "tl") a
   | IsNumber => unary (ws "buri.exact-integer?") a
   | IsSymbol => unary (ws "symbol?") a
   | Spelling => unary (ws "str") a)
End
Definition definition_def:
 definition f = app (ws "define")
   (FSym (function_name f)::(MAP FSym (parameters f) ++
     [FSym (ws "->");syntax (parameters f) (encbody f)]))
End
Definition forms_def:
 forms = [app (ws "tc") [FSym (ws "-")];definition EByte;definition EStr;definition EDatum]
End
val goals = [
 ("encoder_source_parsed", ``read encoder_source_text = SOME forms``),
 ("unterminated_string", ``read (ws (CHR 34::"abc")) = NONE``),
 ("unmatched_list", ``read (ws "(abc") = NONE``),
 ("crossed_delimiters", ``read (ws "([)]") = NONE``),
 ("extra_closer", ``read (ws "(abc))") = NONE``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SourceReader.SourceReader." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SourceReader.SourceReader." goals;
val _ = export_theory();
