open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory buriKLPrimitivesTheory buriKLControlTheory buriKLMetatheoryTheory;
val _ = new_theory "buriKLExamples";

Definition t_def:
 t = of_string
End
Definition P0_def:
 P0 = <| inexact_op := (\p a b. NONE); inexact_cmp := (\p a b. F);
         int_div_inexact := (\a b. NInt 0); float_text := (\x. t "<float>");
         str_other := (\v. NONE); sys_message := (\e. t "system-error");
         absvector_fill := VSym (t "shen.fail!");
         time_value := (\x z. SOME (NInt z)); stack_limit := NONE; heap_limit := NONE |>
End
Definition prim_table_def:
 prim_table = MAP (\p. (t (prim_name p), FPrim p)) all_prims
End
Definition s0_def:
 s0 = <| heap := []; gvals := [(t "*stoutput*", VStream 1)]; gfuns := prim_table |>
End

Type example_env = “:num list # response”
Definition respond_def:
 respond (w:example_env) q = case q of
   QWrite _ _ => (SND w,w)
 | QRead _ _ => (case FST w of [] => (REof,w) | b::bs => (RRead [b],(bs,SND w)))
 | QOpen _ _ => (ROpened 7,w)
 | QClose _ => (RClosed,w)
 | QTime _ => (RTime 42,w)
 | QRandom _ => (RRandom 4,w)
End
Definition quiet_def:
 quiet (w:example_env) = (NONE:env_event option)
End
Definition go_def:
 go fuel e w = run P0 respond quiet (\w. w) fuel
   <| ctl := Eval [] e; kont := []; mem := s0 |> w
End
Definition w0_def:
 w0 = ([], RWrote 1):example_env
End
Definition call_def:
 call f args = ECall (t f) args
End
Definition var_def:
 var x = EVar (t x)
End
Definition example_int_def:
 example_int z = ENum (NInt z)
End
Definition fact_def_def:
 fact_def = EDefun (t "fact") [t "n"]
   (EIf (call "=" [var "n"; example_int 0]) (example_int 1)
     (call "*" [var "n"; call "fact" [call "-" [var "n"; example_int 1]]]))
End

val goals = [
 ("factorial", ``go 400 (ELet (t "d") fact_def (call "fact" [example_int 5])) w0 = VDone [] (Normal (VNum (NInt 120)))``),
 ("currying", ``go 50 (EApp (call "+" [example_int 1]) [example_int 2]) w0 = VDone [] (Normal (VNum (NInt 3)))``),
 ("over_application", ``go 50 (EApp (ELam (t "x") (ELam (t "y") (var "y"))) [example_int 1; example_int 2]) w0 = VDone [] (Normal (VNum (NInt 2)))``),
 ("trap_and_message", ``go 50 (ETrap (call "simple-error" [EStr (t "boom")]) (ELam (t "e") (call "error-to-string" [var "e"]))) w0
 = VDone [] (Normal (VStr (t "boom")))``),
 ("left_to_right", ``go 50 (call "cons" [call "simple-error" [EStr (t "left")]; call "simple-error" [EStr (t "right")]]) w0
 = VDone [] (Error (XUser (t "left")))``),
 ("redefinition", ``go 80 (ELet (t "a") (EDefun (t "f") [t "x"] (example_int 1))
        (ELet (t "b") (EDefun (t "f") [t "x"] (example_int 2)) (call "f" [example_int 0]))) w0
 = VDone [] (Normal (VNum (NInt 2)))``),
 ("vector_aliasing", ``go 80 (ELet (t "v") (call "absvector" [example_int 1]) (ELet (t "w") (var "v")
   (ELet (t "u") (call "address->" [var "w"; example_int 0; example_int 7]) (call "<-address" [var "v"; example_int 0])))) w0
 = VDone [] (Normal (VNum (NInt 7)))``),
 ("vector_bounds", ``go 50 (call "<-address" [call "absvector" [example_int 1]; example_int 3]) w0 = VDone [] (Error XBounds)``),
 ("cond_fallthrough", ``go 20 (ECond [(EBool F, example_int 1)]) w0 = VDone [] (Error XCondFail)``),
 ("nonboolean_if", ``go 20 (EIf (example_int 0) (example_int 1) (example_int 2)) w0 = VDone [] (Error XNotBoolean)``),
 ("closure_equality_undefined", ``go 30 (call "=" [ELam (t "x") (var "x"); ELam (t "x") (var "x")]) w0 = VWrong []``),
 ("eval_kl_data", ``go 50 (call "eval-kl" [call "cons" [ESym (t "+"); call "cons" [example_int 1; call "cons" [example_int 2; ENil]]]]) w0
 = VDone [] (Normal (VNum (NInt 3)))``),
 ("write_success", ``go 30 (call "write-byte" [example_int 65; call "value" [ESym (t "*stoutput*")]]) w0
 = VDone [EvIO (QWrite 1 [65]) (RWrote 1)] (Normal (VNum (NInt 65)))``),
 ("write_failure", ``go 30 (call "write-byte" [example_int 65; call "value" [ESym (t "*stoutput*")]]) ([], RFailed ENoSpace)
 = VDone [EvIO (QWrite 1 [65]) (RFailed ENoSpace)] (Error (XIO ENoSpace))``),
 ("partial_write", ``go 30 (call "write-byte" [example_int 65; call "value" [ESym (t "*stoutput*")]]) ([], RWrote 0)
 = VDone [EvIO (QWrite 1 [65]) (RWrote 0)] (Error (XIO EShortWrite))``),
 ("read_then_eof", ``go 40 (call "cons" [call "read-byte" [EVar (t "s")]; example_int 0]) w0 = VDone [] (Error (XUnboundVar (t "s")))``),
 ("open_and_read", ``go 40 (call "read-byte" [call "open" [EStr (t "f"); ESym (t "in")]]) ([9], RWrote 1)
 = VDone [EvIO (QOpen (t "f") DIn) (ROpened 7); EvIO (QRead 7 1) (RRead [9])] (Normal (VNum (NInt 9)))``),
 ("small_fuel_exhausts", ``go 0 (EIf (EBool T) (example_int 1) (example_int 2)) w0 = VExhausted []``),
 ("enough_fuel_decides", ``go 5 (EIf (EBool T) (example_int 1) (example_int 2)) w0 = VDone [] (Normal (VNum (NInt 1)))``),
 ("exhaustion_does_not_imply_divergence", ``
   ?c w. run P0 respond quiet (\w. w) 0 c w = VExhausted [] /\
         ~behaves (rstep P0 respond quiet (\w. w)) (cfinal P0) (c,w) (Diverges [])``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL KLExamples.KLExamples." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "KLExamples.KLExamples." goals;
val _ = export_theory();
