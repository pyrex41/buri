open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory stringTheory optionTheory;
val _ = new_theory "buriKLSyntax";

(* Natural code points for names and texts, integer values and raw float payloads. *)
Definition text_eqb_def:
 (text_eqb ([]:num list) [] = T) /\
 (text_eqb (x::xs) (y::ys) = (x = y /\ text_eqb xs ys)) /\
 (text_eqb _ _ = F)
End
Definition of_string_def:
 of_string s = MAP ORD s
End
Datatype:
 kl_number = NInt int | NFloat num
End
Datatype:
 prim = PIntern
 | PPos | PTlstr | PCn | PStr | PStringP | PNToString | PStringToN
 | PSet | PValue
 | PSimpleError | PErrorToString
 | PCons | PHd | PTl | PConsP
 | PEqual | PEvalKL
 | PAbsvector | PAddressSet | PAddressGet | PAbsvectorP
 | PWriteByte | PReadByte | POpen | PClose
 | PGetTime
 | PAdd | PSub | PMul | PDiv | PGt | PLt | PGe | PLe | PNumberP
End
Definition all_prims_def:
 all_prims = [PIntern; PPos; PTlstr; PCn; PStr; PStringP; PNToString; PStringToN; PSet; PValue;
  PSimpleError; PErrorToString; PCons; PHd; PTl; PConsP; PEqual; PEvalKL;
  PAbsvector; PAddressSet; PAddressGet; PAbsvectorP; PWriteByte; PReadByte; POpen; PClose;
  PGetTime; PAdd; PSub; PMul; PDiv; PGt; PLt; PGe; PLe; PNumberP]
End
Definition prim_name_def:
 prim_name p = case p of PIntern => "intern" | PPos => "pos" | PTlstr => "tlstr" | PCn => "cn" | PStr => "str"
 | PStringP => "string?" | PNToString => "n->string" | PStringToN => "string->n"
 | PSet => "set" | PValue => "value" | PSimpleError => "simple-error"
 | PErrorToString => "error-to-string" | PCons => "cons" | PHd => "hd" | PTl => "tl"
 | PConsP => "cons?" | PEqual => "=" | PEvalKL => "eval-kl" | PAbsvector => "absvector"
 | PAddressSet => "address->" | PAddressGet => "<-address" | PAbsvectorP => "absvector?"
 | PWriteByte => "write-byte" | PReadByte => "read-byte" | POpen => "open" | PClose => "close"
 | PGetTime => "get-time" | PAdd => "+" | PSub => "-" | PMul => "*" | PDiv => "/"
 | PGt => ">" | PLt => "<" | PGe => ">=" | PLe => "<=" | PNumberP => "number?"
End
Datatype:
 special = SIf | SAnd | SOr | SCond | STrapError | SDefun | SLambda | SLet | SFreeze | SType
End
Definition all_specials_def:
 all_specials = [SIf; SAnd; SOr; SCond; STrapError; SDefun; SLambda; SLet; SFreeze; SType]
End
Definition special_name_def:
 special_name p = case p of SIf => "if" | SAnd => "and" | SOr => "or" | SCond => "cond" | STrapError => "trap-error"
 | SDefun => "defun" | SLambda => "lambda" | SLet => "let" | SFreeze => "freeze" | SType => "type"
End
Definition prim_arity_def:
 (prim_arity PIntern = (1:num)) /\
 (prim_arity PTlstr = 1) /\
 (prim_arity PStr = 1) /\
 (prim_arity PStringP = 1) /\
 (prim_arity PNToString = 1) /\
 (prim_arity PStringToN = 1) /\
 (prim_arity PValue = 1) /\
 (prim_arity PSimpleError = 1) /\
 (prim_arity PErrorToString = 1) /\
 (prim_arity PHd = 1) /\
 (prim_arity PTl = 1) /\
 (prim_arity PConsP = 1) /\
 (prim_arity PEvalKL = 1) /\
 (prim_arity PAbsvector = 1) /\
 (prim_arity PAbsvectorP = 1) /\
 (prim_arity PReadByte = 1) /\
 (prim_arity PClose = 1) /\
 (prim_arity PGetTime = 1) /\
 (prim_arity PNumberP = 1) /\
 (prim_arity PPos = 2) /\
 (prim_arity PCn = 2) /\
 (prim_arity PSet = 2) /\
 (prim_arity PCons = 2) /\
 (prim_arity PEqual = 2) /\
 (prim_arity PAddressGet = 2) /\
 (prim_arity PWriteByte = 2) /\
 (prim_arity POpen = 2) /\
 (prim_arity PAdd = 2) /\
 (prim_arity PSub = 2) /\
 (prim_arity PMul = 2) /\
 (prim_arity PDiv = 2) /\
 (prim_arity PGt = 2) /\
 (prim_arity PLt = 2) /\
 (prim_arity PGe = 2) /\
 (prim_arity PLe = 2) /\
 (prim_arity PAddressSet = 3)
End
Datatype:
 expr = ENum kl_number | EStr (num list) | ESym (num list) | EBool bool | ENil
      | EVar (num list) | ELam (num list) expr | ELet (num list) expr expr
      | EIf expr expr expr | EAnd expr expr | EOr expr expr | ECond ((expr # expr) list)
      | ETrap expr expr | EFreeze expr | EType expr
      | EDefun (num list) ((num list) list) expr | EApp expr (expr list)
      | ECall (num list) (expr list)
End
Definition special_of_def:
 special_of e = case e of
   EIf _ _ _ => SOME SIf | EAnd _ _ => SOME SAnd | EOr _ _ => SOME SOr
 | ECond _ => SOME SCond | ETrap _ _ => SOME STrapError | EDefun _ _ _ => SOME SDefun
 | ELam _ _ => SOME SLambda | ELet _ _ _ => SOME SLet | EFreeze _ => SOME SFreeze
 | EType _ => SOME SType | _ => NONE
End
val goals = [
 ("text_eqb_eq", ``!a b. (text_eqb a b = T) <=> (a = b)``),
 ("text_eqb_refl", ``!a. text_eqb a a = T``),
 ("text_eqb_neq", ``!a b. (text_eqb a b = F) <=> a <> b``),
 ("all_prims_complete", ``!p. MEM p all_prims``),
 ("all_specials_complete", ``!s. MEM s all_specials``),
 ("canonical_kl_surface", ``LENGTH all_prims = 36 /\ LENGTH all_specials = 10 /\
    ALL_DISTINCT (MAP prim_name all_prims ++ MAP special_name all_specials)``)
];
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL KLSyntax.KLSyntax." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals;
val _ = buriTerm.emit "KLSyntax.KLSyntax." goals;
val _ = export_theory();
