open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriWireTheory;
val _ = new_theory "buriEncoder";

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
Datatype:
  evalue = EText wstr | ENumber num | EBoolean bool | EData datum
End
Datatype:
  efunction = EByte | EStr | EDatum
End
Datatype:
  operation = Cat | Zero | Half | Even | Prev | Empty | Code | Tail |
              ByteRange | IsNil | IsPair | Head | Rest | IsNumber | IsSymbol | Spelling
End
Datatype:
  expr = ELit evalue | EFail wstr | EVar num | EIf expr expr expr | ELet expr expr |
         EOp operation expr expr | ECall efunction expr expr
End
Definition dummy_def:
 dummy = ELit (ENumber 0)
End
Definition wappend_def:
 (wappend WNil ys = ys) /\
 (wappend (WCons c xs) ys = WCons c (wappend xs ys))
End
Definition encbody_def:
 (encbody f = case f of
   EByte => EIf (EOp Zero (EVar 1) dummy) (ELit (EText WNil))
              (ELet (EOp Half (EVar 0) dummy)
                (EOp Cat (EIf (EOp Even (EVar 1) (EVar 0)) (ELit (EText (bit_text [F]))) (ELit (EText (bit_text [T]))))
                  (ECall EByte (EVar 0) (EOp Prev (EVar 2) dummy))))
| EStr => EIf (EOp Empty (EVar 0) dummy) (ELit (EText (bit_text [F])))
            (ELet (EOp Code (EVar 0) dummy)
              (EIf (EOp ByteRange (EVar 0) dummy)
                (EOp Cat (ELit (EText (bit_text [T])))
                  (EOp Cat (ECall EByte (EVar 0) (ELit (ENumber 8)))
                    (ECall EStr (EOp Tail (EVar 1) dummy) dummy)))
                (EFail (ws "Wire atoms require byte strings"))))
| EDatum => EIf (EOp IsNil (EVar 0) dummy) (ELit (EText (bit_text [F;F])))
              (EIf (EOp IsPair (EVar 0) dummy)
                (EOp Cat (ELit (EText (bit_text [T])))
                  (EOp Cat (ECall EDatum (EOp Head (EVar 0) dummy) dummy)
                    (ECall EDatum (EOp Rest (EVar 0) dummy) dummy)))
                (EIf (EOp IsNumber (EVar 0) dummy)
                  (EOp Cat (ELit (EText (bit_text [F;T;T]))) (ECall EStr (EOp Spelling (EVar 0) dummy) dummy))
                  (EIf (EOp IsSymbol (EVar 0) dummy)
                    (EOp Cat (ELit (EText (bit_text [F;T;F]))) (ECall EStr (EOp Spelling (EVar 0) dummy) dummy))
                    (EFail (ws "Unsupported wire datum")))))
 )
End
Definition primitive_def:
 (primitive Cat (EText x) (EText y) = SOME (EText (wappend x y))) /\
 (primitive Zero (ENumber n) _ = SOME (EBoolean (n = 0))) /\
 (primitive Half (ENumber n) _ = SOME (ENumber (n DIV 2))) /\
 (primitive Even (ENumber n) (ENumber h) = SOME (EBoolean (n = h * 2))) /\
 (primitive Prev (ENumber (SUC n)) _ = SOME (ENumber n)) /\
 (primitive Empty (EText s) _ = SOME (EBoolean (s = WNil))) /\
 (primitive Code (EText (WCons c s)) _ = SOME (ENumber (octet c))) /\
 (primitive Tail (EText (WCons c s)) _ = SOME (EText s)) /\
 (primitive ByteRange (ENumber n) _ = SOME (EBoolean (n < 256))) /\
 (primitive IsNil (EData d) _ = SOME (EBoolean (d = DNil))) /\
 (primitive IsPair (EData d) _ = SOME (EBoolean (? h t. d = Cons h t))) /\
 (primitive Head (EData (Cons h t)) _ = SOME (EData h)) /\
 (primitive Rest (EData (Cons h t)) _ = SOME (EData t)) /\
 (primitive IsNumber (EData d) _ = SOME (EBoolean (?s. d = Atom T s))) /\
 (primitive IsSymbol (EData d) _ = SOME (EBoolean (?s. d = Atom F s))) /\
 (primitive Spelling (EData (Atom tag s)) _ = SOME (EText s)) /\
 (primitive _ _ _ = NONE)
End
Datatype:
  eresult = Returned evalue | Exhausted | Stuck
End
Definition lookup_def:
 (lookup [] i = NONE) /\
 (lookup (x::xs) 0 = SOME x) /\
 (lookup (x::xs) (SUC i) = lookup xs i)
End
Definition result_of_def:
 (result_of NONE = Stuck) /\ (result_of (SOME v) = Returned v)
End
Definition continue_def:
 (continue (Returned v) k = k v) /\
 (continue Stuck k = Stuck) /\
 (continue Exhausted k = Exhausted)
End
Definition eval_def:
 (eval 0 env e = Exhausted) /\
 (eval (SUC n) env e =
   case e of
     ELit v => Returned v
   | EFail msg => Stuck
   | EVar i => result_of (lookup env i)
   | EIf c a b => continue (eval n env c)
       (\v. case v of EBoolean flag => eval n env (if flag then a else b) | _ => Stuck)
   | ELet a b => continue (eval n env a) (\x. eval n (x::env) b)
   | EOp p a b => continue (eval n env a) (\x.
       continue (eval n env b) (\y. result_of (primitive p x y)))
   | ECall f a b => continue (eval n env a) (\x.
       continue (eval n env b) (\y. eval n [x;y] (encbody f))))
End
Definition evaluates_def:
 evaluates env e v <=> ?fuel. eval fuel env e = Returned v
End
Definition byte_bits_def:
 (byte_bits n 0 = []) /\
 (byte_bits n (SUC k) = ~(n = (n DIV 2) * 2) :: byte_bits (n DIV 2) k)
End

Definition unary_def:
 unary p a = EOp p a dummy
End
Definition text_def:
 text s = ELit (EText s)
End
Definition wjoin_def:
 wjoin xs = FOLDR wappend WNil xs
End
Definition function_name_def:
 (function_name EByte = ws "buri.wire-byte") /\
 (function_name EStr = ws "buri.wire-string") /\
 (function_name EDatum = ws "buri.wire")
End
Definition par1_def:
 par1 name a = wjoin [ws "(";name;ws " ";a;ws ")"]
End
Definition par2_def:
 par2 name a b = wjoin [ws "(";name;ws " ";a;ws " ";b;ws ")"]
End
Definition quoted_def:
 quoted s = wjoin [ws [CHR 34];s;ws [CHR 34]]
End
Definition render_op_def:
 render_op p a b = case p of
 Cat => par2 (ws "cn") a b
 | Zero => par2 (ws "=") a (ws "0")
 | Half => par1 (ws "floor") (par2 (ws "/") a (ws "2"))
 | Even => par2 (ws "=") a (par2 (ws "*") b (ws "2"))
 | Prev => par2 (ws "-") a (ws "1")
 | Empty => par2 (ws "=") a (quoted WNil)
 | Code => par1 (ws "string->n") (par2 (ws "pos") a (ws "0"))
 | Tail => par1 (ws "tlstr") a
 | ByteRange => par2 (ws "and") (par2 (ws ">=") a (ws "0")) (par2 (ws "<") a (ws "256"))
 | IsNil => par2 (ws "=") a (ws "[]")
 | IsPair => par1 (ws "cons?") a
 | Head => par1 (ws "hd") a
 | Rest => par1 (ws "tl") a
 | IsNumber => par1 (ws "buri.exact-integer?") a
 | IsSymbol => par1 (ws "symbol?") a
 | Spelling => par1 (ws "str") a
End
Definition render_def:
 (render names (EFail msg) = par1 (ws "simple-error") (quoted msg)) /\
 (render names (ELit v) =
    case v of EText s => quoted s
    | ENumber n => if n = 0 then ws "0" else if n = 8 then ws "8" else ws "UNSUPPORTED_NUMBER"
    | _ => ws "UNSUPPORTED_LITERAL") /\
 (render names (EVar i) = case lookup names i of SOME x => x | NONE => ws "UNBOUND") /\
 (render names (EIf c a b) = wjoin [ws "(if ";render names c;ws " ";render names a;
                                    ws " ";render names b;ws ")"]) /\
 (render names (ELet a b) = wjoin [ws "(let Local ";render names a;ws " ";
                                    render (ws "Local"::names) b;ws ")"]) /\
 (render names (EOp p a b) = render_op p (render names a) (render names b)) /\
 (render names (ECall f a b) =
    if f = EByte then par2 (function_name f) (render names a) (render names b)
    else par1 (function_name f) (render names a))
End
Definition parameters_def:
 (parameters EByte = [ws "N";ws "Count"]) /\
 (parameters EStr = [ws "S"]) /\
 (parameters EDatum = [ws "X"])
End
Definition render_definition_def:
 render_definition f = wjoin [ws "(define ";function_name f;ws " ";
   (case f of EByte => ws "N Count -> " | EStr => ws "S -> " | EDatum => ws "X -> ");
   render (parameters f) (encbody f);ws ")"]
End
Definition newline_def:
 newline = ws [CHR 10]
End
Definition source_def:
 source = wjoin [ws "(tc -)";newline;render_definition EByte;newline;
                 render_definition EStr;newline;render_definition EDatum;newline]
End

(* Closed propositions corresponding to every theorem in Encoder.v. *)
val goals = [
 ("eval_monotone", ``!n env e v m. eval n env e = Returned v /\ n <= m ==>
                              eval m env e = Returned v``),
 ("lit_evaluates", ``!env v. evaluates env (ELit v) v``),
 ("var_evaluates", ``!env i v. lookup env i = SOME v ==> evaluates env (EVar i) v``),
 ("op_evaluates", ``!env p a b x y v. evaluates env a x /\ evaluates env b y /\
                    primitive p x y = SOME v ==> evaluates env (EOp p a b) v``),
 ("if_evaluates", ``!env c a b flag v. evaluates env c (EBoolean flag) /\
                    evaluates env (if flag then a else b) v ==>
                    evaluates env (EIf c a b) v``),
 ("let_evaluates", ``!env a b x v. evaluates env a x /\ evaluates (x::env) b v ==>
                    evaluates env (ELet a b) v``),
 ("call_evaluates", ``!env f a b x y v. evaluates env a x /\ evaluates env b y /\
                    evaluates [x;y] (encbody f) v ==> evaluates env (ECall f a b) v``),
 ("evaluation_deterministic", ``!env e x y. evaluates env e x /\ evaluates env e y ==> x = y``),
 ("byte_correct", ``!count n. evaluates [ENumber n;ENumber count] (encbody EByte)
                    (EText (bit_text (byte_bits n count)))``),
 ("byte_ascii", ``!c. byte_bits (octet c) 8 = char_bits c``),
 ("bit_text_app", ``!a b. bit_text (a ++ b) = wappend (bit_text a) (bit_text b)``),
 ("string_correct", ``!s. evaluates [EText s;ENumber 0] (encbody EStr)
                    (EText (bit_text (string_bits s)))``),
 ("datum_correct", ``!d. evaluates [EData d;ENumber 0] (encbody EDatum)
                    (EText (capture d))``),
 ("encoder_output_unique", ``!d v. evaluates [EData d;ENumber 0] (encbody EDatum) v ==>
                    v = EText (capture d)``),
 ("encoder_decodes", ``!d out. evaluates [EData d;ENumber 0] (encbody EDatum) (EText out) ==>
                    decode_text out = SOME d``)
]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
  then print ("BURI_GOAL Encoder.Encoder." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "Encoder.Encoder." goals
val _ = export_theory()
