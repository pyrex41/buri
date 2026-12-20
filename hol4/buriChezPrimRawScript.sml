open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriChezNpReaderTheory buriChezNpCoreTheory buriChezNpCaptureInputTheory buriChezNpValidateTheory buriChezPrimRawInputTheory;
val _ = new_theory "buriChezPrimRaw";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["source", "field", "name", "op", "body", "raw"];
Definition sec_name_def:
 sec_name (s:(string # string) # string option) = FST (FST s)
End
Definition sec_pretty_def:
 sec_pretty (s:(string # string) # string option) = SND (FST s)
End
Definition sec_raw_def:
 sec_raw (s:(string # string) # string option) = SND s
End
Definition find_raw_sec_def:
 find_raw_sec name = FIND (\s. sec_name s = name) buriChezPrimRawInput$raw_sections
End
Definition raw_text_def:
 raw_text name = case find_raw_sec name of SOME s => sec_raw s | NONE => NONE
End
Definition raw_pretty_text_def:
 raw_pretty_text name = OPTION_MAP sec_pretty (find_raw_sec name)
End
Definition raw_datum_def:
 raw_datum name = case raw_text name of
   SOME t => buriChezNpReader$read_exactly t | NONE => NONE
End
Definition raw_pretty_datum_def:
 raw_pretty_datum name = case raw_pretty_text name of
   SOME t => buriChezNpReader$read_exactly t | NONE => NONE
End
Definition no_raw_names_def:
 no_raw_names = MAP sec_name
   (FILTER (\s. case sec_raw s of SOME _ => F | NONE => T) buriChezPrimRawInput$raw_sections)
End
Definition all_raw_read_def:
 all_raw_read = EVERY (\s. case sec_raw s of
    SOME t => (case buriChezNpReader$read_exactly t of SOME _ => T | NONE => F)
  | NONE => T) buriChezPrimRawInput$raw_sections
End

Definition opaque_atoms_def:
 (opaque_atoms (buriChezNpReader$Atom a) = if TAKE 2 a = "#<" then [a] else []) /\
 (opaque_atoms (buriChezNpReader$Str s) = []) /\
 (opaque_atoms (buriChezNpReader$Lst xs) = opaque_atoms_go xs) /\
 (opaque_atoms (buriChezNpReader$Vec xs) = opaque_atoms_go xs) /\
 (opaque_atoms (buriChezNpReader$Rec xs) = opaque_atoms_go xs) /\
 (opaque_atoms (buriChezNpReader$Dot xs t) = opaque_atoms_go xs ++ opaque_atoms t) /\
 (opaque_atoms (buriChezNpReader$Def n y) = opaque_atoms y) /\
 (opaque_atoms (buriChezNpReader$Ref n) = []) /\
 (opaque_atoms_go [] = []) /\
 (opaque_atoms_go (y::ys) = opaque_atoms y ++ opaque_atoms_go ys)
End

Definition nodup_string_def:
 (nodup_string ([]:string list) = []) /\
 (nodup_string (x::xs) =
   if MEM x xs then nodup_string xs else x::nodup_string xs)
End
Definition opaque_of_def:
 opaque_of name = case raw_datum name of
   SOME d => nodup_string (opaque_atoms d) | NONE => ["#<unread>"]
End
Definition expression_passes_def:
 expression_passes = TAKE 31 (MAP FST buriChezNpCaptureInput$np_sections)
End
Definition block_passes_def:
 block_passes =
   ["np-expose-basic-blocks"; "np-remove-repeater-blocks!"; "np-propagate-pariahty!";
    "np-add-in-links!"; "np-compute-loop-depth!"; "np-weight-references!";
    "np-remove-repeater-blocks-again!"; "np-optimize-block-order!"]
End
Definition raw_identity_holds_def:
 raw_identity_holds ((a,b),(tag:string)) =
   case (raw_datum a,raw_datum b) of
     (SOME x,SOME y) => buriChezNpCore$check_printed_identity x y
   | _ => F
End
Definition field_names_def:
 (field_names [] = SOME []) /\
 (field_names (buriChezNpReader$Atom k::_::r) = OPTION_MAP (CONS k) (field_names r)) /\
 (field_names _ = NONE)
End
Definition field_def:
 (field k (buriChezNpReader$Atom k'::v::r) = if k = k' then SOME v else field k r) /\
 (field k _ = NONE)
End
Definition list_string_eqb_def:
 list_string_eqb (a:string list) b = (if a = b then T else F)
End
Definition is_bool_atom_def:
 is_bool_atom opt = case opt of
   SOME (buriChezNpReader$Atom a) => (a = "#t" \/ a = "#f") | _ => F
End
Definition is_atom_def:
 is_atom s opt = case opt of SOME (buriChezNpReader$Atom a) => a = s | _ => F
End
Definition info_call_fields_def:
 info_call_fields = ["src="; "sexpr="; "check?="; "pariah?="; "error?=";
                     "shift-attachment?="; "shift-consumer-attachment?*="]
End

Definition call_info_ok_def:
 call_info_ok info op_is_primref =
   case info of
     buriChezNpReader$Rec (buriChezNpReader$Atom ty::fs) =>
       ty = "info:info-call" /\
       (case field_names fs of SOME ns => list_string_eqb ns info_call_fields | NONE => F) /\
       is_atom "#f" (field "shift-attachment?=" fs) /\
       (case field "shift-consumer-attachment?*=" fs of SOME (buriChezNpReader$Lst []) => T | _ => F) /\
       is_bool_atom (field "pariah?=" fs) /\ is_bool_atom (field "error?=" fs) /\
       (is_atom "#t" (field "check?=" fs) \/
        (is_atom "#f" (field "check?=" fs) /\ op_is_primref))
   | _ => F
End

Definition info_lambda_fields_def:
 info_lambda_fields = ["src="; "sexpr="; "libspec="; "interface*="; "dcl*="; "flags="; "fv*="; "name=";
   "well-known?="; "closure-rep="; "ctci="; "pinfo*="; "seqno="]
End

Definition lambda_info_ok_def:
 lambda_info_ok info ifaces =
   case info of
     buriChezNpReader$Rec (buriChezNpReader$Atom ty::fs) =>
       ty = "info:info-lambda" /\
       (case field_names fs of SOME ns => list_string_eqb ns info_lambda_fields | NONE => F) /\
       (case field "interface*=" fs of SOME (buriChezNpReader$Lst xs) => buriChezNpReader$sexp_eqb (buriChezNpReader$Lst xs) (buriChezNpReader$Lst ifaces) | _ => F)
   | _ => F
End

Definition clause_iface_def:
 clause_iface c = case c of buriChezNpReader$Lst [_;_;n;_] => n | _ => buriChezNpReader$Atom ""
End

Definition raw_dlam_def:
 raw_dlam d x = case x of
   buriChezNpReader$Lst (buriChezNpReader$Atom kw::info::cs) =>
     (if kw = "case-lambda" /\ lambda_info_ok info (MAP clause_iface cs)
      then buriChezNpCore$traverse_opt (buriChezNpCore$dclause d) cs else NONE)
 | _ => NONE
End

Definition raw_app_def:
 raw_app d info g args =
   if call_info_ok info (buriChezNpCore$is_primref g) then buriChezNpCore$dapp d g args else NONE
End

Definition denote_raw_step_def:
 denote_raw_step mrv d x = case x of
   buriChezNpReader$Atom a => OPTION_MAP buriChezNpCore$CVar (buriChezNpCore$is_uvar_atom x)
 | buriChezNpReader$Rec rs => (if buriChezNpCore$is_primref x then SOME (buriChezNpCore$CPrim x) else NONE)
 | buriChezNpReader$Lst (buriChezNpReader$Atom kw::rest) =>
   (if kw = "quote" then (case rest of [z] => SOME (buriChezNpCore$CQuote z) | _ => NONE)
    else if kw = "case-lambda" then OPTION_MAP buriChezNpCore$CLam (raw_dlam d x)
    else if kw = "if" then
      (case rest of [a;b;c] => (case (d a,d b,d c) of
        (SOME u,SOME v,SOME z) => SOME (buriChezNpCore$CIf u v z) | _ => NONE) | _ => NONE)
    else if kw = "seq" then
      (case rest of [a;b] => (case (d a,d b) of
        (SOME u,SOME v) => SOME (buriChezNpCore$CSeq u v) | _ => NONE) | _ => NONE)
    else if kw = "let" then
      (case rest of [buriChezNpReader$Lst bs;body] =>
        (case (buriChezNpCore$traverse_opt (buriChezNpCore$dbinding d) bs,d body) of
           (SOME b,SOME c) => SOME (buriChezNpCore$CLet b c) | _ => NONE) | _ => NONE)
    else if kw = "letrec" then
      (case rest of [buriChezNpReader$Lst bs;body] =>
        (case (buriChezNpCore$traverse_opt (buriChezNpCore$dbinding (raw_dlam d)) bs,d body) of
           (SOME b,SOME c) => SOME (buriChezNpCore$CLetrec b c) | _ => NONE) | _ => NONE)
    else if kw = "call" then
      (if mrv then (case rest of info::buriChezNpReader$Atom "#f"::g::args => raw_app d info g args | _ => NONE)
       else (case rest of info::g::args => raw_app d info g args | _ => NONE))
    else NONE)
 | _ => NONE
End

Definition denote_raw_def:
 (denote_raw mrv 0 x = NONE) /\
 (denote_raw mrv (SUC f) x = denote_raw_step mrv (denote_raw mrv f) x)
End

Definition denote_raw_program_def:
 denote_raw_program mrv x = case buriChezNpReader$expand_graph x of
   SOME y => (case y of buriChezNpReader$Lst (buriChezNpReader$Atom "case-lambda"::_) => denote_raw mrv buriChezNpCore$denote_fuel y
             | _ => NONE)
 | NONE => NONE
End

Definition sem_raw_def:
 sem_raw mrv prim order truthy fuel x w =
   OPTION_MAP (\c. buriChezNpCore$eval prim order truthy fuel [] (buriChezNpCore$CCall c []) w) (denote_raw_program mrv x)
End

Definition raw_or_nil_def:
 raw_or_nil opt = case opt of SOME x => x | NONE => buriChezNpReader$Lst []
End

Definition suppress_input_def:
 suppress_input = raw_or_nil (raw_datum "np-sanitize-bindings")
End

Definition suppress_output_def:
 suppress_output = raw_or_nil (raw_datum "np-suppress-procedure-checks")
End

Definition mrvs_raw_output_def:
 mrvs_raw_output = raw_or_nil (raw_datum "np-recognize-mrvs")
End

Definition var_call_def:
 var_call chk = buriChezNpReader$Lst [buriChezNpReader$Atom "case-lambda";
       buriChezNpReader$Rec [buriChezNpReader$Atom "info:info-lambda"; buriChezNpReader$Atom "src="; buriChezNpReader$Atom "#f"; buriChezNpReader$Atom "sexpr="; buriChezNpReader$Atom "#f";
            buriChezNpReader$Atom "libspec="; buriChezNpReader$Atom "#f"; buriChezNpReader$Atom "interface*="; buriChezNpReader$Lst [buriChezNpReader$Atom "1"]; buriChezNpReader$Atom "dcl*="; buriChezNpReader$Lst [];
            buriChezNpReader$Atom "flags="; buriChezNpReader$Atom "0"; buriChezNpReader$Atom "fv*="; buriChezNpReader$Lst []; buriChezNpReader$Atom "name="; buriChezNpReader$Atom "#f";
            buriChezNpReader$Atom "well-known?="; buriChezNpReader$Atom "#f"; buriChezNpReader$Atom "closure-rep="; buriChezNpReader$Atom "closure";
            buriChezNpReader$Atom "ctci="; buriChezNpReader$Atom "#f"; buriChezNpReader$Atom "pinfo*="; buriChezNpReader$Lst []; buriChezNpReader$Atom "seqno="; buriChezNpReader$Atom "0"];
       buriChezNpReader$Lst [buriChezNpReader$Atom "clause"; buriChezNpReader$Lst [buriChezNpReader$Atom "f.1"]; buriChezNpReader$Atom "1";
            buriChezNpReader$Lst [buriChezNpReader$Atom "call";
                 buriChezNpReader$Rec [buriChezNpReader$Atom "info:info-call"; buriChezNpReader$Atom "src="; buriChezNpReader$Atom "#f"; buriChezNpReader$Atom "sexpr="; buriChezNpReader$Atom "#f";
                      buriChezNpReader$Atom "check?="; buriChezNpReader$Atom chk; buriChezNpReader$Atom "pariah?="; buriChezNpReader$Atom "#f"; buriChezNpReader$Atom "error?="; buriChezNpReader$Atom "#f";
                      buriChezNpReader$Atom "shift-attachment?="; buriChezNpReader$Atom "#f"; buriChezNpReader$Atom "shift-consumer-attachment?*="; buriChezNpReader$Lst []];
                 buriChezNpReader$Atom "f.1"]]]
End

(* Parsing notation in Rocq. *)
Definition check_raw_def:
 check_raw m1 m2 input output =
   buriChezNpCore$same_some (denote_raw_program m1 input) (denote_raw_program m2 output)
End

val goals = [
("raw_trace_pass_order", ``MAP sec_name raw_sections = MAP FST np_sections``),
 ("raw_coverage", ``
   LENGTH (FILTER (λs. IS_SOME (sec_raw s)) raw_sections) = 39 /\
   no_raw_names =
  ["do-live-analysis!"; "record-call-live!"; "do-spillable-conflict!"; "assign-frame!";
   "record-inspector-information!"; "assign-new-frame!"; "record-fp-offsets!";
   "finalize-frame-locations!"; "select-instructions!"; "do-unspillable-conflict!";
   "assign-registers!"; "finalize-register-locations!"; "expose-overflow-check-blocks!";
   "do-live-analysis!"; "record-call-live!"; "do-spillable-conflict!"; "assign-frame!";
   "record-inspector-information!"; "assign-new-frame!"; "record-fp-offsets!";
   "finalize-frame-locations!"; "select-instructions!"; "do-unspillable-conflict!";
   "assign-registers!"; "finalize-register-locations!"; "expose-overflow-check-blocks!";
   "np-generate-code"]``),
 ("raw_codegen_same", ``raw_pretty_text "np-generate-code" = section_text "np-generate-code"``),
 ("raw_sections_read", ``all_raw_read = T``),
 ("raw_opaque_census", ``
   (if expression_passes = [] then "" else LAST expression_passes) = "np-expose-allocation-pointer" /\
   EVERY (λn. EVERY (λs. "#<void>" = s) (opaque_of n)) expression_passes = T /\
   FOLDR (λx xs. if MEM x xs then xs else x::xs) [] (FLAT (MAP opaque_of block_passes)) =
     ["#<live-info>"; "#<procedure asm-check-flag-internal>"; "#<procedure asm-relop-internal>";
      "#<procedure>"; "#<procedure asm-kill>"; "#<procedure asm-asm-call-internal>"]``),
 ("raw_identity_passes", ``
   MAP raw_identity_holds identity_passes = [T;F;T;T;T;T;T;T;T;T] /\
   (let names = MAP (λp. SND (FST p)) identity_passes in
    if 1 < LENGTH names then EL 1 names else "") = "np-suppress-procedure-checks"``),
 ("check_raw_sound", ``!m1 m2 input output.
   same_some (denote_raw_program m1 input) (denote_raw_program m2 output) = T ==>
   (?c. denote_raw_program m1 input = SOME c /\ denote_raw_program m2 output = SOME c) /\
   (!prim order truthy fuel (w:'a).
     sem_raw m1 prim order truthy fuel input w = sem_raw m2 prim order truthy fuel output w /\
     sem_raw m1 prim order truthy fuel input w <> NONE)``),
 ("suppress_raw_changed", ``sexp_eqb suppress_input suppress_output = F``),
("suppress_raw_checked", ``
   buriChezNpCore$same_some (denote_raw_program F suppress_input)
     (denote_raw_program F suppress_output) = T``),
 ("suppress_raw_preserves", ``
   !(prim:buriChezNpReader$sexp -> buriChezNpCore$value list -> 'a ->
           (buriChezNpCore$value # 'a) option) order truthy fuel w.
   sem_raw F prim order truthy fuel suppress_input w =
   sem_raw F prim order truthy fuel suppress_output w``),
 ("suppress_raw_matches_printed", ``
   denote_raw_program F suppress_output =
   buriChezNpCore$denote_program F
     (buriChezNpValidate$datum_or_nil (raw_pretty_datum "np-suppress-procedure-checks"))``),
 ("mrvs_raw_checked", ``
   buriChezNpCore$same_some (denote_raw_program F suppress_output)
     (denote_raw_program T mrvs_raw_output) = T``),
 ("raw_rejects_wrong_pairs", ``
   buriChezNpCore$same_some (denote_raw_program F suppress_input)
     (denote_raw_program F (raw_or_nil (raw_datum "np-name-anonymous-lambda"))) = F /\
   buriChezNpCore$same_some (denote_raw_program F mrvs_raw_output)
     (denote_raw_program T suppress_output) = F /\
   denote_raw_program F (var_call "#f") = NONE /\
   denote_raw_program F (var_call "#t") =
     SOME (CLam [(["f.1"], CCall (CVar "f.1") [])])``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL ChezPrimRaw." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezPrimRaw." goals;
val _ = export_theory();
