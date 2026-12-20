(* Historical Shen-CL samples only. Each goal fixes its inputs and fuel. *)
open HolKernel Parse boolLib bossLib arithmeticTheory listTheory stringTheory
     buriCLLoweringTheory buriCLLoweringCaptureTheory;
val _ = new_theory "buriCLLoweringSamples";
val _ = numLib.prefer_num();

Definition ce_1_def:
 ce_1 x (ignored:sv) =
 if sv_eqb x (VSym "x") then LOk (VSym "x") else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_2_def:
 ce_2 x (ignored:sv) =
 if sv_eqb x (VSym "true") then LOk (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_3_def:
 ce_3 x (ignored:sv) =
 if sv_eqb x (VSym "false") then LOk (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_4_def:
 ce_4 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "cons?") (VCons (VSym "x") VNil)) then LOk (VCons (VSym "IF") (VCons (VCons (VSym "CONSP") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_5_def:
 ce_5 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "and") (VCons (VCons (VSym "cons?") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "=") (VCons (VSym "x") (VCons (VNum "1") VNil))) VNil))) then LOk (VCons (VSym "and") (VCons (VCons (VSym "IF") (VCons (VCons (VSym "CONSP") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) (VCons (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.numeric-equal") (VCons (VSym "x") (VCons (VNum "1") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VCons (VSym "not") (VCons (VCons (VSym "string?") (VCons (VSym "y") VNil)) VNil)) then LOk (VCons (VSym "not") (VCons (VCons (VSym "IF") (VCons (VCons (VSym "STRINGP") (VCons (VSym "y") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) VNil)) else
 LUnsupported
End
Definition ce_6_def:
 ce_6 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "or") (VCons (VCons (VSym "number?") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "empty?") (VCons (VSym "x") VNil)) VNil))) then LOk (VCons (VSym "or") (VCons (VCons (VSym "IF") (VCons (VCons (VSym "NUMBERP") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) (VCons (VCons (VSym "IF") (VCons (VCons (VSym "NULL") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) VNil))) else
 if sv_eqb x (VCons (VSym "hd") (VCons (VSym "x") VNil)) then LOk (VCons (VSym "CAR") (VCons (VSym "x") VNil)) else
 if sv_eqb x (VCons (VSym "tl") (VCons (VSym "x") VNil)) then LOk (VCons (VSym "CDR") (VCons (VSym "x") VNil)) else
 LUnsupported
End
Definition ce_7_def:
 ce_7 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "not") (VCons (VCons (VSym "=") (VCons (VSym "x") (VCons (VStr "s") VNil))) VNil)) then LOk (VCons (VSym "not") (VCons (VCons (VSym "IF") (VCons (VCons (VSym "EQUAL") (VCons (VSym "x") (VCons (VStr "s") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) VNil)) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_8_def:
 ce_8 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "=") (VCons (VSym "x") (VCons (VSym "a") VNil))) then LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQ") (VCons (VSym "x") (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 if sv_eqb x (VSym "c") then LOk (VCons (VSym "QUOTE") (VCons (VSym "c") VNil)) else
 LUnsupported
End
Definition ce_9_def:
 ce_9 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "=") (VCons (VSym "x") (VCons VNil VNil))) then LOk (VCons (VSym "IF") (VCons (VCons (VSym "NULL") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_10_def:
 ce_10 x (ignored:sv) =
 if sv_eqb x (VCons (VSym ">") (VCons (VSym "x") (VCons (VNum "1") VNil))) then LOk (VCons (VSym "shen-cl.greater?") (VCons (VSym "x") (VCons (VNum "1") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_11_def:
 ce_11 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "<=") (VCons (VSym "x") (VCons (VNum "1") VNil))) then LOk (VCons (VSym "shen-cl.less-than-or-equal-to?") (VCons (VSym "x") (VCons (VNum "1") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_12_def:
 ce_12 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "let") (VCons (VSym "y") (VCons (VCons (VSym "f") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "<=") (VCons (VSym "y") (VCons (VNum "2") VNil))) VNil)))) then LOk (VCons (VSym "LET") (VCons (VCons (VCons (VSym "y") (VCons (VCons (VSym "f") (VCons (VSym "x") VNil)) VNil)) VNil) (VCons (VCons (VSym "shen-cl.less-than-or-equal-to?") (VCons (VSym "y") (VCons (VNum "2") VNil))) VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_13_def:
 ce_13 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "do") (VCons (VCons (VSym "print") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "boolean?") (VCons (VSym "x") VNil)) VNil))) then LOk (VCons (VSym "PROGN") (VCons (VCons (VSym "print") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.boolean-p") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_14_def:
 ce_14 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "if") (VCons (VSym "x") (VCons (VCons (VSym "cons?") (VCons (VSym "y") VNil)) (VCons (VSym "false") VNil)))) then LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.true?") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "IF") (VCons (VCons (VSym "CONSP") (VCons (VSym "y") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_15_def:
 ce_15 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "=") (VCons (VNum "1") (VCons (VSym "x") VNil))) then LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.numeric-equal") (VCons (VNum "1") (VCons (VSym "x") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_16_def:
 ce_16 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VNum "1") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VNum "1") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_17_def:
 ce_17 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VNum "1") (VCons (VSym "x") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VNum "1") (VCons (VSym "x") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_18_def:
 ce_18 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VStr "s") (VCons (VSym "x") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VStr "s") (VCons (VSym "x") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_19_def:
 ce_19 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VStr "s") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VStr "s") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_20_def:
 ce_20 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VCons (VSym "fail") VNil) VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VCons (VSym "fail") VNil) VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_21_def:
 ce_21 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VCons (VSym "fail") VNil) (VCons (VSym "x") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VCons (VSym "fail") VNil) (VCons (VSym "x") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_22_def:
 ce_22 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons VNil VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VCons (VSym "QUOTE") (VCons VNil VNil)) VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_23_def:
 ce_23 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons VNil (VCons (VSym "x") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VCons (VSym "QUOTE") (VCons VNil VNil)) (VCons (VSym "x") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_24_def:
 ce_24 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VSym "sym") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VCons (VSym "QUOTE") (VCons (VSym "sym") VNil)) VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_25_def:
 ce_25 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VSym "sym") (VCons (VSym "x") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VCons (VSym "QUOTE") (VCons (VSym "sym") VNil)) (VCons (VSym "x") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_26_def:
 ce_26 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VSym "y") VNil))) then LOk (VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VSym "y") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_27_def:
 ce_27 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.greater-than-or-equal-to?") (VCons (VSym "x") (VCons (VNum "1") VNil))) then LOk (VCons (VSym "shen-cl.greater-than-or-equal-to?") (VCons (VSym "x") (VCons (VNum "1") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_28_def:
 ce_28 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "shen-cl.less?") (VCons (VSym "x") (VCons (VNum "1") VNil))) then LOk (VCons (VSym "shen-cl.less?") (VCons (VSym "x") (VCons (VNum "1") VNil))) else
 if sv_eqb x (VSym "a") then LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) else
 if sv_eqb x (VSym "b") then LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) else
 LUnsupported
End
Definition ce_29_def:
 ce_29 x (ignored:sv) =
 if sv_eqb x (VCons (VSym "f") (VCons (VSym "x") VNil)) then LOk (VCons (VSym "f") (VCons (VSym "x") VNil)) else
 if sv_eqb x (VCons (VSym "g") (VCons (VSym "x") VNil)) then LOk (VCons (VSym "FUNCALL") (VCons (VCons (VSym "g") VNil) (VCons (VSym "x") VNil))) else
 if sv_eqb x (VCons (VSym "h") (VCons (VSym "x") VNil)) then LOk (VCons (VSym "h") (VCons (VSym "x") VNil)) else
 LUnsupported
End
val goals = [
 ("if_sample_1", “run 64 (lowering_defs captured_lowering) ce_1 EMIT_IF
 [(VSym "x"); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.true?") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_2", “run 64 (lowering_defs captured_lowering) ce_2 EMIT_IF
 [(VSym "true"); (VSym "a"); (VSym "b"); VNil] = LOk (VCons (VSym "QUOTE") (VCons (VSym "a") VNil))”),
 ("if_sample_3", “run 64 (lowering_defs captured_lowering) ce_3 EMIT_IF
 [(VSym "false"); (VSym "a"); (VSym "b"); VNil] = LOk (VCons (VSym "QUOTE") (VCons (VSym "b") VNil))”),
 ("if_sample_4", “run 64 (lowering_defs captured_lowering) ce_4 EMIT_IF
 [(VCons (VSym "cons?") (VCons (VSym "x") VNil)); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "CONSP") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_5", “run 64 (lowering_defs captured_lowering) ce_5 EMIT_IF
 [(VCons (VSym "and") (VCons (VCons (VSym "cons?") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "=") (VCons (VSym "x") (VCons (VNum "1") VNil))) VNil))); (VSym "a"); (VCons (VSym "not") (VCons (VCons (VSym "string?") (VCons (VSym "y") VNil)) VNil)); (VCons (VSym "x") (VCons (VSym "y") VNil))] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "AND") (VCons (VCons (VSym "CONSP") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "shen-cl.numeric-equal") (VCons (VSym "x") (VCons (VNum "1") VNil))) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "not") (VCons (VCons (VSym "IF") (VCons (VCons (VSym "STRINGP") (VCons (VSym "y") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "true") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "false") VNil)) VNil)))) VNil)) VNil))))”),
 ("if_sample_6", “run 64 (lowering_defs captured_lowering) ce_6 EMIT_IF
 [(VCons (VSym "or") (VCons (VCons (VSym "number?") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "empty?") (VCons (VSym "x") VNil)) VNil))); (VCons (VSym "hd") (VCons (VSym "x") VNil)); (VCons (VSym "tl") (VCons (VSym "x") VNil)); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "OR") (VCons (VCons (VSym "NUMBERP") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "NULL") (VCons (VSym "x") VNil)) VNil))) (VCons (VCons (VSym "CAR") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "CDR") (VCons (VSym "x") VNil)) VNil))))”),
 ("if_sample_7", “run 64 (lowering_defs captured_lowering) ce_7 EMIT_IF
 [(VCons (VSym "not") (VCons (VCons (VSym "=") (VCons (VSym "x") (VCons (VStr "s") VNil))) VNil)); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "NOT") (VCons (VCons (VSym "EQUAL") (VCons (VSym "x") (VCons (VStr "s") VNil))) VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_8", “run 64 (lowering_defs captured_lowering) ce_8 EMIT_IF
 [(VCons (VSym "=") (VCons (VSym "x") (VCons (VSym "a") VNil))); (VSym "b"); (VSym "c"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQ") (VCons (VSym "x") (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "c") VNil)) VNil))))”),
 ("if_sample_9", “run 64 (lowering_defs captured_lowering) ce_9 EMIT_IF
 [(VCons (VSym "=") (VCons (VSym "x") (VCons VNil VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "NULL") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_10", “run 64 (lowering_defs captured_lowering) ce_10 EMIT_IF
 [(VCons (VSym ">") (VCons (VSym "x") (VCons (VNum "1") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym ">") (VCons (VSym "x") (VCons (VNum "1") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_11", “run 64 (lowering_defs captured_lowering) ce_11 EMIT_IF
 [(VCons (VSym "<=") (VCons (VSym "x") (VCons (VNum "1") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "<=") (VCons (VSym "x") (VCons (VNum "1") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_12", “run 64 (lowering_defs captured_lowering) ce_12 EMIT_IF
 [(VCons (VSym "let") (VCons (VSym "y") (VCons (VCons (VSym "f") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "<=") (VCons (VSym "y") (VCons (VNum "2") VNil))) VNil)))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "LET") (VCons (VCons (VCons (VSym "y") (VCons (VCons (VSym "f") (VCons (VSym "x") VNil)) VNil)) VNil) (VCons (VCons (VSym "<=") (VCons (VSym "y") (VCons (VNum "2") VNil))) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_13", “run 64 (lowering_defs captured_lowering) ce_13 EMIT_IF
 [(VCons (VSym "do") (VCons (VCons (VSym "print") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "boolean?") (VCons (VSym "x") VNil)) VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "PROGN") (VCons (VCons (VSym "print") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "shen-cl.boolean-p") (VCons (VSym "x") VNil)) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_14", “run 64 (lowering_defs captured_lowering) ce_14 EMIT_IF
 [(VCons (VSym "if") (VCons (VSym "x") (VCons (VCons (VSym "cons?") (VCons (VSym "y") VNil)) (VCons (VSym "false") VNil)))); (VSym "a"); (VSym "b"); (VCons (VSym "x") (VCons (VSym "y") VNil))] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.true?") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "CONSP") (VCons (VSym "y") VNil)) (VCons VNil VNil)))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_15", “run 64 (lowering_defs captured_lowering) ce_15 EMIT_IF
 [(VCons (VSym "=") (VCons (VNum "1") (VCons (VSym "x") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.numeric-equal") (VCons (VNum "1") (VCons (VSym "x") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_16", “run 64 (lowering_defs captured_lowering) ce_16 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VNum "1") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.numeric-equal") (VCons (VSym "x") (VCons (VNum "1") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_17", “run 64 (lowering_defs captured_lowering) ce_17 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VNum "1") (VCons (VSym "x") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.numeric-equal") (VCons (VSym "x") (VCons (VNum "1") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_18", “run 64 (lowering_defs captured_lowering) ce_18 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VStr "s") (VCons (VSym "x") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQUAL") (VCons (VStr "s") (VCons (VSym "x") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_19", “run 64 (lowering_defs captured_lowering) ce_19 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VStr "s") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQUAL") (VCons (VSym "x") (VCons (VStr "s") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_20", “run 64 (lowering_defs captured_lowering) ce_20 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VCons (VSym "fail") VNil) VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQ") (VCons (VSym "x") (VCons (VCons (VSym "fail") VNil) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_21", “run 64 (lowering_defs captured_lowering) ce_21 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VCons (VSym "fail") VNil) (VCons (VSym "x") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQ") (VCons (VCons (VSym "fail") VNil) (VCons (VSym "x") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_22", “run 64 (lowering_defs captured_lowering) ce_22 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons VNil VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "NULL") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_23", “run 64 (lowering_defs captured_lowering) ce_23 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons VNil (VCons (VSym "x") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "NULL") (VCons (VSym "x") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_24", “run 64 (lowering_defs captured_lowering) ce_24 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VSym "sym") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQ") (VCons (VSym "x") (VCons (VCons (VSym "QUOTE") (VCons (VSym "sym") VNil)) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_25", “run 64 (lowering_defs captured_lowering) ce_25 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VSym "sym") (VCons (VSym "x") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "EQ") (VCons (VSym "x") (VCons (VCons (VSym "QUOTE") (VCons (VSym "sym") VNil)) VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_26", “run 64 (lowering_defs captured_lowering) ce_26 EMIT_IF
 [(VCons (VSym "shen-cl.equal?") (VCons (VSym "x") (VCons (VSym "y") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") (VCons (VSym "y") VNil))] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.absequal") (VCons (VSym "x") (VCons (VSym "y") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_27", “run 64 (lowering_defs captured_lowering) ce_27 EMIT_IF
 [(VCons (VSym "shen-cl.greater-than-or-equal-to?") (VCons (VSym "x") (VCons (VNum "1") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym ">=") (VCons (VSym "x") (VCons (VNum "1") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_28", “run 64 (lowering_defs captured_lowering) ce_28 EMIT_IF
 [(VCons (VSym "shen-cl.less?") (VCons (VSym "x") (VCons (VNum "1") VNil))); (VSym "a"); (VSym "b"); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "<") (VCons (VSym "x") (VCons (VNum "1") VNil))) (VCons (VCons (VSym "QUOTE") (VCons (VSym "a") VNil)) (VCons (VCons (VSym "QUOTE") (VCons (VSym "b") VNil)) VNil))))”),
 ("if_sample_29", “run 64 (lowering_defs captured_lowering) ce_29 EMIT_IF
 [(VCons (VSym "f") (VCons (VSym "x") VNil)); (VCons (VSym "g") (VCons (VSym "x") VNil)); (VCons (VSym "h") (VCons (VSym "x") VNil)); (VCons (VSym "x") VNil)] = LOk (VCons (VSym "IF") (VCons (VCons (VSym "shen-cl.true?") (VCons (VCons (VSym "f") (VCons (VSym "x") VNil)) VNil)) (VCons (VCons (VSym "FUNCALL") (VCons (VCons (VSym "g") VNil) (VCons (VSym "x") VNil))) (VCons (VCons (VSym "h") (VCons (VSym "x") VNil)) VNil))))”),
 ("opt_sample_1", “run 64 (lowering_defs captured_lowering) (λx y. LUnsupported) OPT
 [(VCons (VSym "QUOTE") (VCons (VSym "true") VNil))] = LOk (VSym "T")”),
 ("opt_sample_2", “run 64 (lowering_defs captured_lowering) (λx y. LUnsupported) OPT
 [(VCons (VSym "QUOTE") (VCons (VSym "false") VNil))] = LOk VNil”),
 ("opt_sample_3", “run 64 (lowering_defs captured_lowering) (λx y. LUnsupported) OPT
 [(VCons (VSym "QUOTE") (VCons (VSym "other") VNil))] = LOk (VCons (VSym "shen-cl.true?") (VCons (VCons (VSym "QUOTE") (VCons (VSym "other") VNil)) VNil))”),
 ("opt_sample_4", “run 64 (lowering_defs captured_lowering) (λx y. LUnsupported) OPT
 [(VCons (VSym "PROGN") (VCons (VSym "a") (VCons (VCons (VSym "b") (VCons (VSym "x") VNil)) VNil)))] = LOk (VCons (VSym "PROGN") (VCons (VSym "a") (VCons (VCons (VSym "shen-cl.true?") (VCons (VCons (VSym "b") (VCons (VSym "x") VNil)) VNil)) VNil)))”),
 ("opt_sample_5", “run 64 (lowering_defs captured_lowering) (λx y. LUnsupported) OPT
 [(VCons (VSym "LET*") (VCons (VCons (VCons (VSym "x") (VCons (VNum "1") VNil)) VNil) (VCons (VCons (VSym "f") (VCons (VSym "x") VNil)) VNil)))] = LOk (VCons (VSym "LET*") (VCons (VCons (VCons (VSym "x") (VCons (VNum "1") VNil)) VNil) (VCons (VCons (VSym "shen-cl.true?") (VCons (VCons (VSym "f") (VCons (VSym "x") VNil)) VNil)) VNil)))”)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL CLLoweringSamples." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "CLLoweringSamples." goals;
val _ = export_theory();
