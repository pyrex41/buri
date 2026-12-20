open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriNativeTheory;
val _ = new_theory "buriDecodeFacts";

Definition dmany_def:
 (dmany (f:value -> expr option) [] = SOME []) /\
 (dmany f (x::xs) =
   case (f x,dmany f xs) of (SOME e,SOME es) => SOME (e::es) | _ => NONE)
End
Definition dbindings_def:
 (dbindings f body [] = SOME body) /\
 (dbindings f body (x::xs) =
   case (elements x,dbindings f body xs) of
     (SOME [Symbol s;a],SOME b) => OPTION_MAP (\e. Let s e b) (f a)
   | _ => NONE)
End
Definition dcases_def:
 (dcases f [] = NONE) /\
 (dcases f (x::xs) =
   case elements x of
     SOME [c;b] =>
       if c = Boolean T then (if xs = [] then f b else NONE)
       else (case (f c,f b,dcases f xs) of
          (SOME i,SOME j,SOME k) => SOME (If i j k) | _ => NONE)
   | _ => NONE)
End
Definition keywords_def:
 keywords = ["quote";"if";"let";"let*";"cond";"and";"or"]
End

(* Native lifts the three local fixpoints out of decode. *)
val goals = [
 ("many_inline", ``!n xs. decode_many (decode n) xs = dmany (decode n) xs``),
 ("decode_default", ``!n s t. ~MEM s keywords ==>
    decode (SUC n) (Pair (Symbol s) t) =
      (case elements t of SOME xs => OPTION_MAP (Call s) (dmany (decode n) xs)
                       | NONE => NONE)``),
 ("decode_call", ``!n f xs. ~MEM f keywords ==>
    decode (SUC n) (L (Symbol f::xs)) = OPTION_MAP (Call f) (dmany (decode n) xs)``),
 ("dmany_mono", ``!d d'. (!x e. d x = SOME e ==> d' x = SOME e) ==>
    !xs es. dmany d xs = SOME es ==> dmany d' xs = SOME es``),
 ("dbindings_mono", ``!d d'. (!x e. d x = SOME e ==> d' x = SOME e) ==>
    !body xs e. dbindings d body xs = SOME e ==> dbindings d' body xs = SOME e``),
 ("dcases_mono", ``!d d'. (!x e. d x = SOME e ==> d' x = SOME e) ==>
    !cs e. dcases d cs = SOME e ==> dcases d' cs = SOME e``),
 ("bindings_inline", ``!n body xs. decode_bindings (decode n) xs (SOME body) =
    dbindings (decode n) body xs``),
 ("cases_inline", ``!n cs. decode_cases (decode n) cs = dcases (decode n) cs``),
 ("decode_step_mono", ``!n m. (!x e. decode n x = SOME e ==> decode m x = SOME e) ==>
    !v e. decode (SUC n) v = SOME e ==> decode (SUC m) v = SOME e``),
 ("decode_succ", ``!n v e. decode n v = SOME e ==> decode (SUC n) v = SOME e``),
 ("decode_monotone", ``!n m v e. n <= m ==> decode n v = SOME e ==> decode m v = SOME e``),
 ("dmany_monotone", ``!n m xs es. n <= m ==> dmany (decode n) xs = SOME es ==>
    dmany (decode m) xs = SOME es``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL DecodeFacts.DecodeFacts." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "DecodeFacts.DecodeFacts." goals;
val _ = export_theory();
