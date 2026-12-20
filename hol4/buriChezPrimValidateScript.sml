open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriChezLayoutTheory buriChezWordTheory buriChezNpReaderTheory buriChezNpCoreTheory buriChezPrimRawInputTheory buriChezPrimRawTheory buriChezPrimExpandTheory buriChezPrimBlocksTheory;
val _ = new_theory "buriChezPrimValidate";
val _ = numLib.prefer_num();
val _ = List.app (ignore o hide) ["env", "body", "run", "op", "x", "label", "info", "prim", "world", "var"];
Definition find_binding_def:
 (find_binding name [] = NONE) /\
 (find_binding name (item::r) =
    case item of
      buriChezNpReader$Lst [buriChezNpReader$Atom n; e] =>
        (if n = name then SOME e else find_binding name r)
    | _ => find_binding name r)
End

Definition clause_parts_def:
 clause_parts name opt =
   case OPTION_MAP buriChezNpReader$expand_graph opt of
     SOME (SOME (buriChezNpReader$Lst [buriChezNpReader$Atom label_kw; buriChezNpReader$Lst bs; _])) =>
       (if label_kw = "labels" then
          (case find_binding name bs of
             SOME (buriChezNpReader$Lst [buriChezNpReader$Atom cl; clause_info;
               buriChezNpReader$Lst [buriChezNpReader$Atom c; formals; mcp; n; bod]]) =>
               (if cl = "case-lambda" /\ c = "clause" then
                  SOME ((((clause_info,formals),mcp),n),bod) else NONE)
           | _ => NONE)
        else NONE)
   | _ => NONE
End

Definition fname_def:
 fname = "kl:buri-arm-add.17"
End

Definition expand_in_parts_def:
 expand_in_parts = clause_parts fname (buriChezPrimRaw$raw_datum "np-unbox-fp-vars!")
End

Definition expand_out_parts_def:
 expand_out_parts = clause_parts fname (buriChezPrimRaw$raw_datum "$np-expand-primitives")
End

Definition frame_of_def:
 frame_of (opt:((((buriChezNpReader$sexp # buriChezNpReader$sexp) # buriChezNpReader$sexp) # buriChezNpReader$sexp) # buriChezNpReader$sexp) option) = OPTION_MAP FST opt
End

Definition body_w_def:
 body_w (opt:((((buriChezNpReader$sexp # buriChezNpReader$sexp) # buriChezNpReader$sexp) # buriChezNpReader$sexp) # buriChezNpReader$sexp) option) =
   case opt of
     SOME (_,b) =>
       (case buriChezPrimExpand$wden buriChezPrimExpand$wden_fuel b of
          SOME e => e | NONE => buriChezPrimExpand$WGoto "")
   | NONE => buriChezPrimExpand$WGoto ""
End

Definition expand_in_def:
 expand_in = body_w expand_in_parts
End

Definition expand_out_def:
 expand_out = body_w expand_out_parts
End

Definition expand_next_def:
 expand_next = body_w (clause_parts fname (buriChezPrimRaw$raw_datum "np-place-overflow-and-trap"))
End

Definition wrong_mask_def:
 wrong_mask =
  buriChezPrimExpand$WIf (buriChezPrimExpand$PLogNotTest (buriChezPrimExpand$WLogor (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13")) (buriChezPrimExpand$TImm 3))
    (buriChezPrimExpand$WLet "t.19" (buriChezPrimExpand$WAddOvfl (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13"))
       (buriChezPrimExpand$WIf buriChezPrimExpand$POverflow
          (buriChezPrimExpand$WLabel "Lfail.20" (buriChezPrimExpand$WPariah (buriChezPrimExpand$WCallLib "+" [buriChezPrimExpand$TVar "V3015.12"; buriChezPrimExpand$TVar "V3016.13"])))
          (buriChezPrimExpand$WTriv (buriChezPrimExpand$TVar "t.19"))))
    (buriChezPrimExpand$WGoto "Lfail.20")
End

Definition wrong_entry_def:
 wrong_entry =
  buriChezPrimExpand$WIf (buriChezPrimExpand$PLogNotTest (buriChezPrimExpand$WLogor (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13")) (buriChezPrimExpand$TImm 7))
    (buriChezPrimExpand$WLet "t.19" (buriChezPrimExpand$WAddOvfl (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13"))
       (buriChezPrimExpand$WIf buriChezPrimExpand$POverflow
          (buriChezPrimExpand$WLabel "Lfail.20" (buriChezPrimExpand$WPariah (buriChezPrimExpand$WCallLib "-" [buriChezPrimExpand$TVar "V3015.12"; buriChezPrimExpand$TVar "V3016.13"])))
          (buriChezPrimExpand$WTriv (buriChezPrimExpand$TVar "t.19"))))
    (buriChezPrimExpand$WGoto "Lfail.20")
End

Definition wrong_order_def:
 wrong_order =
  buriChezPrimExpand$WIf (buriChezPrimExpand$PLogNotTest (buriChezPrimExpand$WLogor (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13")) (buriChezPrimExpand$TImm 7))
    (buriChezPrimExpand$WLet "t.19" (buriChezPrimExpand$WAddOvfl (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13"))
       (buriChezPrimExpand$WIf buriChezPrimExpand$POverflow
          (buriChezPrimExpand$WLabel "Lfail.20" (buriChezPrimExpand$WPariah (buriChezPrimExpand$WCallLib "+" [buriChezPrimExpand$TVar "V3016.13"; buriChezPrimExpand$TVar "V3015.12"])))
          (buriChezPrimExpand$WTriv (buriChezPrimExpand$TVar "t.19"))))
    (buriChezPrimExpand$WGoto "Lfail.20")
End

Definition block_in_def:
 block_in = buriChezPrimRaw$raw_or_nil (buriChezPrimRaw$raw_datum "np-remove-repeater-blocks-again!")
End

Definition block_out_def:
 block_out = buriChezPrimRaw$raw_or_nil (buriChezPrimRaw$raw_datum "np-optimize-block-order!")
End

val goals = [
("expand_frame_kept", ``
   frame_of expand_in_parts = frame_of expand_out_parts /\
   OPTION_MAP (λ((((i,f),m),n),b). (f,n)) expand_in_parts =
     SOME (buriChezNpReader$Lst [buriChezNpReader$Atom "V3015.12";buriChezNpReader$Atom "V3016.13"],
           buriChezNpReader$Atom "2")``),
 ("expand_in_is_plus", ``
   expand_in = buriChezPrimExpand$WCallPrim "+" [buriChezPrimExpand$TVar "V3015.12";buriChezPrimExpand$TVar "V3016.13"]``),
 ("expand_out_shape", ``
   expand_out =
   buriChezPrimExpand$WIf (buriChezPrimExpand$PLogNotTest (buriChezPrimExpand$WLogor (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13")) (buriChezPrimExpand$TImm 7))
     (buriChezPrimExpand$WLet "t.19" (buriChezPrimExpand$WAddOvfl (buriChezPrimExpand$TVar "V3015.12") (buriChezPrimExpand$TVar "V3016.13"))
       (buriChezPrimExpand$WIf buriChezPrimExpand$POverflow
         (buriChezPrimExpand$WLabel "Lfail.20" (buriChezPrimExpand$WPariah (buriChezPrimExpand$WCallLib "+" [buriChezPrimExpand$TVar "V3015.12";buriChezPrimExpand$TVar "V3016.13"])))
         (buriChezPrimExpand$WTriv (buriChezPrimExpand$TVar "t.19"))))
     (buriChezPrimExpand$WGoto "Lfail.20")``),
 ("expand_plus_buri_arm_add_checked", ``
   buriChezPrimExpand$check_expand_plus expand_in expand_out = T``),
("expand_plus_buri_arm_add_preserves", ``!prim lib.
   buriChezPrimExpand$fix_plus_contract prim ==> buriChezPrimExpand$lib_plus_is_prim prim lib ==>
   !va vb (w:'a) fuel. buriChezWord$word_ok va ==> buriChezWord$word_ok vb ==> 6 <= fuel ==>
   buriChezPrimExpand$run prim lib fuel [("V3015.12",va);("V3016.13",vb)] expand_out w =
   buriChezPrimExpand$run prim lib fuel [("V3015.12",va);("V3016.13",vb)] expand_in w``),
 ("plus_out_ok", ``buriChezPrimExpand$plus_expansion "V3015.12" "V3016.13" expand_out = T``),
 ("expanded_fast_path_shen", ``!prim lib x y (w:'a) fuel.
   buriChezWord$fx_range x ==> buriChezWord$fx_range y ==> buriChezWord$fx_range (x + y) ==>
   6 <= fuel ==>
   buriChezPrimExpand$run prim lib fuel
     [("V3015.12",buriChezWord$fx_enc x);("V3016.13",buriChezWord$fx_enc y)] expand_out w =
   SOME (buriChezWord$fx_enc (x + y),w)``),
 ("expanded_slow_path", ``!prim lib va vb (w:'a) fuel. 6 <= fuel ==>
   (buriChezWord$chez_mask_or va vb <> 0 \/ buriChezPrimExpand$signed_overflow va vb = T) ==>
   buriChezPrimExpand$run prim lib fuel [("V3015.12",va);("V3016.13",vb)] expand_out w =
   lib "+" [va;vb] w``),
("expand_rejects_wrong", ``
   expand_next = buriChezPrimExpand$WGoto "" /\
   buriChezPrimExpand$check_expand_plus expand_in expand_next = F /\
   buriChezPrimExpand$check_expand_plus expand_in wrong_mask = F /\
   buriChezPrimExpand$check_expand_plus expand_in wrong_entry = F /\
   buriChezPrimExpand$check_expand_plus expand_in wrong_order = F``),
 ("block_order_changed", ``buriChezNpReader$sexp_eqb block_in block_out = F``),
 ("block_order_checked", ``buriChezPrimBlocks$check_block_order block_in block_out = T``),
 ("block_order_rejects", ``
   buriChezPrimBlocks$check_block_order
     (buriChezPrimRaw$raw_or_nil (buriChezPrimRaw$raw_datum "np-weight-references!")) block_out = F``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm)
 then print ("BURI_GOAL ChezPrimValidate." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezPrimValidate." goals;
val _ = export_theory();
