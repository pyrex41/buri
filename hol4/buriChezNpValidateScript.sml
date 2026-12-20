(* Ground obligations for the captured tarm64le compilation only. *)
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory int_bitwiseTheory stringTheory buriChezNpReaderTheory
     buriChezNpCoreTheory buriChezNpRelocTheory buriChezNpCaptureInputTheory;
val _ = new_theory "buriChezNpValidate";

Definition sections_def:
 sections = np_sections
End
Definition section_text_def:
 section_text name = OPTION_MAP SND (FIND (\p. FST p = name) sections)
End
Definition pass_datum_def:
 pass_datum name = case section_text name of SOME t => read_exactly t | NONE => NONE
End
Definition datum_or_nil_def:
 datum_or_nil opt = case opt of SOME x => x | NONE => Lst []
End
Definition mrvs_input_def:
 mrvs_input = datum_or_nil (pass_datum "np-suppress-procedure-checks")
End
Definition mrvs_output_def:
 mrvs_output = datum_or_nil (pass_datum "np-recognize-mrvs")
End
Definition identity_passes_def:
 identity_passes =
   [(("np-convert-assignments", "np-sanitize-bindings"), "L4");
   (("np-sanitize-bindings", "np-suppress-procedure-checks"), "L4");
   (("np-convert-closures", "np-optimize-direct-call"), "L6");
   (("np-optimize-direct-call", "np-identify-scc"), "L6");
   (("np-identify-scc", "np-lift-well-known-closures"), "L6");
   (("np-expand/optimize-closures", "np-simplify-if"), "L7");
   (("np-simplify-if", "np-unbox-fp-vars!"), "L7");
   (("np-place-overflow-and-trap", "np-rebind-on-ruined-path"), "L9.5");
   (("np-finalize-loops", "np-optimize-pred-in-value"), "L9.75");
   (("np-add-in-links!", "np-compute-loop-depth!"), "L15a")]
End
Definition identity_holds_def:
 identity_holds ((a,b),lang:string) =
   case (pass_datum a,pass_datum b) of
     (SOME x,SOME y) => check_printed_identity x y
   | _ => F
End
Definition code_record_of_def:
 code_record_of opt = case opt of SOME x => find_code 64 "kl:buri-arm-add" x | NONE => NONE
End
Definition size_of_def:
 size_of (opt:(int # sexp list) option) = case opt of SOME (s,_) => s | NONE => 0
End
Definition layout_of_def:
 layout_of (opt:(int # sexp list) option) =
   case opt of
     SOME (_,es) => (case layout 0 es of SOME r => r | NONE => ([],[]))
   | NONE => ([],[])
End
Definition bytes_or_nil_def:
 bytes_or_nil (opt:int list option) = case opt of SOME b => b | NONE => []
End
Definition table_or_nil_def:
 table_or_nil (opt:(string # num) list option) = case opt of SOME t => t | NONE => []
End
Definition code_record_def:
 code_record = code_record_of (pass_datum "np-generate-code")
End
Definition code_size_def:
 code_size = size_of code_record
End
Definition code_layout_def:
 code_layout = layout_of code_record
End
Definition code_template_def:
 code_template = FST code_layout
End
Definition code_relocs_def:
 code_relocs = SND code_layout
End
Definition captured_bytes_def:
 captured_bytes = bytes_or_nil (bytes_of_hex arm_code_hex)
End
Definition captured_table_def:
 captured_table = table_or_nil (relocs_of_lines (split_lines arm_code_relocs))
End
Definition flip_def:
 flip bs i = overwrite bs i [int_xor (if i < LENGTH bs then EL i bs else 0) 1]
End

(* Expand the parsing-only check_recognize_mrvs notation. *)
val goals = [
 ("trace_pass_order",
  “MAP FST sections =
  ["cpnanopass"; "np-recognize-let"; "np-discover-names"; "np-convert-assignments";
   "np-sanitize-bindings"; "np-suppress-procedure-checks"; "np-recognize-mrvs";
   "np-expand-foreign"; "np-recognize-loops"; "np-recognize-attachment";
   "np-name-anonymous-lambda"; "np-convert-closures"; "np-optimize-direct-call";
   "np-identify-scc"; "np-lift-well-known-closures"; "np-expand/optimize-closures";
   "np-simplify-if"; "np-unbox-fp-vars!"; "$np-expand-primitives";
   "np-place-overflow-and-trap"; "np-rebind-on-ruined-path"; "np-finalize-loops";
   "np-optimize-pred-in-value"; "np-remove-complex-opera*"; "np-push-mrvs";
   "np-normalize-context"; "np-flatten-case-lambda"; "np-insert-trap-check";
   "np-impose-calling-conventions"; "np-expand-hand-coded";
   "np-expose-allocation-pointer"; "np-expose-basic-blocks";
   "np-remove-repeater-blocks!"; "np-propagate-pariahty!"; "np-add-in-links!";
   "np-compute-loop-depth!"; "np-weight-references!";
   "do-live-analysis!"; "record-call-live!"; "do-spillable-conflict!"; "assign-frame!";
   "record-inspector-information!"; "assign-new-frame!"; "record-fp-offsets!";
   "finalize-frame-locations!"; "select-instructions!"; "do-unspillable-conflict!";
   "assign-registers!"; "finalize-register-locations!"; "expose-overflow-check-blocks!";
   "do-live-analysis!"; "record-call-live!"; "do-spillable-conflict!"; "assign-frame!";
   "record-inspector-information!"; "assign-new-frame!"; "record-fp-offsets!";
   "finalize-frame-locations!"; "select-instructions!"; "do-unspillable-conflict!";
   "assign-registers!"; "finalize-register-locations!"; "expose-overflow-check-blocks!";
   "np-remove-repeater-blocks-again!"; "np-optimize-block-order!"; "np-generate-code"]”),
 ("mrvs_input_read",
  “pass_datum "np-suppress-procedure-checks" = SOME mrvs_input”),
 ("mrvs_output_read",
  “pass_datum "np-recognize-mrvs" = SOME mrvs_output”),
 ("mrvs_buri_arm_add_checked",
  “same_some (denote_program F mrvs_input) (denote_program T mrvs_output) = T”),
 ("mrvs_buri_arm_add_preserves",
  “!prim order truthy fuel (w:'a).
    sem F prim order truthy fuel mrvs_input w = sem T prim order truthy fuel mrvs_output w”),
 ("mrvs_rejects_wrong_pairs",
  “same_some (denote_program F mrvs_input) (denote_program T (datum_or_nil (pass_datum "np-name-anonymous-lambda"))) = F /\
  same_some (denote_program F mrvs_output) (denote_program T mrvs_input) = F”),
 ("identity_passes_checked",
  “EVERY identity_holds identity_passes = T”),
 ("code_shape",
  “code_size = 152 /\
  LENGTH captured_bytes = 152 /\
  MAP r_offset code_relocs = [64; 112; 132] /\
  captured_table = [("#<code doargerr>", 132); ("#<code +>", 112); ("#<code event>", 64)]”),
 ("codegen_buri_arm_add_checked",
  “check_code_object code_template code_relocs code_size captured_bytes captured_table = T”),
 ("codegen_buri_arm_add_instance",
  “captured_bytes = instantiate code_template code_relocs (items_of captured_bytes code_relocs)”),
 ("codegen_rejects_tampering",
  “check_code_object code_template code_relocs code_size (flip captured_bytes 0) captured_table = F /\
  check_code_object code_template code_relocs code_size (flip captured_bytes 76) captured_table = F /\
  check_code_object code_template code_relocs code_size captured_bytes (TL captured_table) = F”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    length (type_vars_in_term tm) = (if id = "mrvs_buri_arm_add_preserves" then 1 else 0)
 then print ("BURI_GOAL ChezNpValidate." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezNpValidate." goals;
val _ = export_theory();
