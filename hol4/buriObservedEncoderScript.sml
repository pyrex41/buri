open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory buriWireTheory buriEncoderTheory buriEncoderNamesTheory
     buriEncoderFrontendTheory buriEncoderSchemeTheory;
val _ = new_theory "buriObservedEncoder";

Definition unary_s_def:
 unary_s p s = SOME (NPrimitive p (NVariable s) unused)
End

Definition observed_one_def:
 observed_one recd s a =
   if s = buriEncoder$ws "kl:floor" then
     (case elements a of SOME [FSym k;FSym x;FNum 2] =>
       if k = buriEncoder$ws "non-rational-/" then unary_s Half x else NONE | _ => NONE)
   else if s = buriEncoder$ws "char->integer" then
     (case elements a of SOME [FSym k;str;FNum 0] =>
       (case elements str of SOME [FSym j;inner] =>
         (case elements inner of SOME [FSym i;FSym x;FNum 0] =>
           if k = buriEncoder$ws "string-ref" /\ j = buriEncoder$ws "string" /\ i = buriEncoder$ws "string-ref"
           then unary_s Code x else NONE | _ => NONE)
        | _ => NONE)
      | _ => NONE)
   else if s = buriEncoder$ws "kl:_scm.assert-boolean" then
     (case elements a of SOME [FSym k;FSym x] =>
       if k = buriEncoder$ws "kl:buri.exact-integer?" then unary_s IsNumber x else NONE | _ => NONE)
   else if s = buriEncoder$ws "kl:buri.wire-string" then binary (NInvoke EStr) (recd a) (SOME unused)
   else if s = buriEncoder$ws "kl:buri.wire" then binary (NInvoke EDatum) (recd a) (SOME unused)
   else case a of FSym x =>
     if s = buriEncoder$ws "null?" then unary_s IsNil x else
     if s = buriEncoder$ws "pair?" then unary_s IsPair x else
     if s = buriEncoder$ws "car" then unary_s Head x else
     if s = buriEncoder$ws "cdr" then unary_s Rest x else
     if s = buriEncoder$ws "kl:symbol?" then unary_s IsSymbol x else
     if s = buriEncoder$ws "kl:str" then unary_s Spelling x else NONE
   | _ => NONE
End

(* The substring expansion commits to the special case before checking
   the binding and length. A failed check there must not fall through. *)
Definition observed_let_def:
 observed_let recd bindings tm = case elements bindings of
   SOME [binding] =>
     (let ordinary = (case elements binding of SOME [FSym x;a] =>
         binary (NBind x) (recd a) (recd tm) | _ => NONE)
      in case elements tm of SOME [FSym k;FSym t;FNum 1;len] =>
        if k = buriEncoder$ws "substring" then
          (case (elements binding,elements len) of
            (SOME [FSym v;FSym x],SOME [FSym j;FSym u]) =>
              if j = buriEncoder$ws "string-length" /\ v = t /\ v = u then unary_s Tail x else NONE
           | _ => NONE)
        else ordinary
      | _ => ordinary)
 | _ => NONE
End

Definition observed_two_def:
 observed_two recd binds s a b =
   if s = buriEncoder$ws "let" then observed_let recd a b else
   if s = buriEncoder$ws "let*" then binds a b else
   if s = buriEncoder$ws "string-append" then binary (NPrimitive Cat) (recd a) (recd b) else
   if s = buriEncoder$ws "kl:buri.wire-byte" then binary (NInvoke EByte) (recd a) (recd b) else
   if s = buriEncoder$ws "and" then
     (case (elements a,elements b) of
       (SOME [FSym l;FSym x;FNum 0],SOME [FSym h;FSym y;FNum 256]) =>
        if l = buriEncoder$ws ">=" /\ h = buriEncoder$ws "<" /\ x = y then unary_s ByteRange x else NONE
      | _ => NONE)
   else if s = buriEncoder$ws "error" then
     (case (elements a,b) of (SOME [FSym k;FSym _],FText msg) =>
       if k = buriEncoder$ws "quote" then SOME (NError msg) else NONE | _ => NONE)
   else case a of FSym x =>
     if s = buriEncoder$ws "eqv?" /\ b = FNum 0 then unary_s Zero x else
     if s = buriEncoder$ws "equal?" /\ b = FText WNil then unary_s Empty x else
     if s = buriEncoder$ws "-" /\ b = FNum 1 then unary_s Prev x else
     if s = buriEncoder$ws "kl:=" then
       (case elements b of SOME [FSym k;FSym y;FNum 2] =>
         if k = buriEncoder$ws "*" then SOME (NPrimitive Even (NVariable x) (NVariable y)) else NONE
        | _ => NONE)
     else NONE
   | _ => NONE
End

Definition observed_step_def:
 observed_step recd binds d = case d of
   FText s => SOME (NLiteral (EText s))
 | FNum k => SOME (NLiteral (ENumber k))
 | FSym s => SOME (NVariable s)
 | _ => case elements d of
     SOME [FSym s;a] => observed_one recd s a
   | SOME [FSym s;a;b] => observed_two recd binds s a b
   | SOME [FSym s;c;a;b] =>
       if s = buriEncoder$ws "if" then
         (case (recd c,recd a,recd b) of
           (SOME x,SOME y,SOME z) => SOME (NBranch x y z) | _ => NONE)
       else NONE
   | _ => NONE
End
Definition bindings_step_def:
 bindings_step recd binds bindings tm = case bindings of
   FNil => recd tm
 | FPair binding rest =>
    (case elements binding of SOME [FSym x;a] =>
      binary (NBind x) (recd a) (binds rest tm) | _ => NONE)
 | _ => NONE
End
Definition observed_decoders_def:
 (observed_decoders 0 = ((\d. NONE),(\bs tm. NONE))) /\
 (observed_decoders (SUC n) =
   let (recd,binds) = observed_decoders n in
    (observed_step recd binds,bindings_step recd binds))
End
Definition observed_decode_def:
 observed_decode fuel d = FST (observed_decoders fuel) d
End
Definition decode_bindings_def:
 decode_bindings fuel bindings tm = SND (observed_decoders fuel) bindings tm
End

Definition observed_decode_definition_def:
 observed_decode_definition fuel f d = case elements d of
   SOME [FSym k;FPair (FSym name) args;tm] =>
    if k = buriEncoder$ws "define" /\ name = wappend (buriEncoder$ws "kl:") (function_name f)
    then (case (params f args,observed_decode fuel tm) of
       (SOME ns,SOME e) => SOME (NDefn ns e) | _ => NONE)
    else NONE
 | _ => NONE
End
Definition target_ok_def:
 target_ok f d = case nresolve (nparams d) (nexpression d) of
   SOME e => expr_eq_dec e (target f) | NONE => F
End
Definition check_pair_def:
 check_pair fuel f r = case elements r of SOME [src;tgt] =>
   (case (decode_definition fuel f src,observed_decode_definition fuel f tgt) of
     (SOME a,SOME b) => if definition_ok f a /\ target_ok f b then SOME (a,b) else NONE
    | _ => NONE)
 | _ => NONE
End
Definition pair_valid_def:
 pair_valid fuel f r a b <=> ?src tgt.
   elements r = SOME [src;tgt] /\ decode_definition fuel f src = SOME a /\
   observed_decode_definition fuel f tgt = SOME b /\
   nresolve (nparams a) (nexpression a) = SOME (encbody f) /\
   nresolve (nparams b) (nexpression b) = SOME (target f)
End
Definition observed_check_program_def:
 observed_check_program fuel root = case elements root of SOME [a;b;c] =>
   (case (check_pair fuel EByte a,check_pair fuel EStr b,check_pair fuel EDatum c) of
     (SOME (sa,ta),SOME (sb,tb),SOME (sc,tc)) =>
       SOME (assemble sa sb sc,assemble ta tb tc)
    | _ => NONE)
 | _ => NONE
End
Definition coverage_def:
 coverage fuel root sp tp <=> ?a b c sa sb sc ta tb tc.
   elements root = SOME [a;b;c] /\ pair_valid fuel EByte a sa ta /\
   pair_valid fuel EStr b sb tb /\ pair_valid fuel EDatum c sc tc /\
   sp = assemble sa sb sc /\ tp = assemble ta tb tc
End
Definition target_resolves_def:
 target_resolves tp <=> !f. nresolve (nparams (tp f)) (nexpression (tp f)) = SOME (target f)
End
Definition observed_capture_program_def:
 observed_capture_program fuel raw = case raw of
   Cons (Atom F profile) (Cons tagged DNil) =>
    if profile = buriEncoder$ws "buri-observed-encoder-1" then
      (case untag fuel tagged of SOME root =>
        OPTION_MAP (\pair. (root,pair)) (observed_check_program fuel root)
       | NONE => NONE)
    else NONE
 | _ => NONE
End
Definition observed_check_capture_def:
 observed_check_capture fuel bits = case decode_text bits of
   SOME raw => OPTION_MAP (\res. (raw,res)) (observed_capture_program fuel raw)
 | NONE => NONE
End
Definition observed_accepted_def:
 observed_accepted fuel bits = IS_SOME (observed_check_capture fuel bits)
End
Definition resolved_table_def:
 resolved_table (tp:efunction -> ndefinition) f =
   case nresolve (nparams (tp f)) (nexpression (tp f)) of
     SOME e => e | NONE => EFail (buriEncoder$ws "unresolved")
End

val goals = [
 ("target_ok_sound", “!f b. target_ok f b = T ==>
    nresolve (nparams b) (nexpression b) = SOME (target f)”),
 ("check_pair_sound", “!fuel f r a b. check_pair fuel f r = SOME (a,b) ==>
    pair_valid fuel f r a b”),
 ("check_program_coverage", “!fuel root sp tp.
    observed_check_program fuel root = SOME (sp,tp) ==> coverage fuel root sp tp”),
 ("coverage_resolves", “!fuel root sp tp. coverage fuel root sp tp ==>
    nprogram_resolves sp /\ target_resolves tp”),
 ("capture_coverage", “!fuel raw root sp tp.
    observed_capture_program fuel raw = SOME (root,sp,tp) ==> coverage fuel root sp tp”),
 ("accepted_sound", “!fuel bits. observed_accepted fuel bits = T ==>
    ?raw root sp tp. observed_check_capture fuel bits = SOME (raw,root,sp,tp) /\
    capture raw = bits /\ coverage fuel root sp tp /\ nprogram_resolves sp /\ target_resolves tp”),
 ("exec_table", “!p q env e v. (!f. p f = q f) ==> exec p env e v ==> exec q env e v”),
 ("paired_execution", “!sp tp. nprogram_resolves sp ==> target_resolves tp ==>
    !f x y n v. neval n sp (narguments (nparams (sp f)) x y) (nexpression (sp f)) = Returned v ==>
    exec (resolved_table tp) [x;y] (resolved_table tp f) v”),
 ("checked_execution", “!tp. target_resolves tp ==> !d.
    exec (resolved_table tp) [EData d;ENumber 0] (resolved_table tp EDatum) (EText (capture d)) /\
    (!v. exec (resolved_table tp) [EData d;ENumber 0] (resolved_table tp EDatum) v ==>
      v = EText (capture d))”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ObservedEncoder.ObservedEncoder." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ObservedEncoder.ObservedEncoder." goals;
val _ = export_theory();
