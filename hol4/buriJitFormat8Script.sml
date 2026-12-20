open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory intLib buriJitMachineTheory buriJitLoaderTheory;
val _ = new_theory "buriJitFormat8";

(* Shen-JIT v0.21 src/runtime/image.c IMAGE_VERSION 8, ops.h SJ_OPCODES
   and loader.c encode. Scope is one instruction after frame/table setup.
   jitval models the input tree, assuming faithful fixnums and symbol names.
   NONE means outside the accepted fragment. No allocation or error trace. *)
Definition fmt8_operand_def:
 fmt8_operand frame nc v =
   case operand_of v frame nc of
     SOME (OSlot i) => if i < 4294967296 then SOME i else NONE
   | SOME (OConst i) =>
       (* OR bit 31, even when already set. emit checks UINT32_MAX. *)
       if i < 4294967296 then SOME (2147483648 + i MOD 2147483648)
       else NONE
   | NONE => NONE
End

Definition fmt8_encode_def:
 fmt8_encode frame nc insn =
   case vlist insn of
     SOME [VSym name; a; b; c] =>
       (let arg = fmt8_operand frame nc in
        if name = sym "float-load" then
          all_some [SOME 38; small_int a 64; arg b; arg c]
        else if name = sym "float-store" then
          all_some [SOME 39; arg a; arg b; small_int c 64]
        else NONE)
   | _ => NONE
End

(* ops.h bytecode_pack. Four possible continuation bytes and a final
   byte suffice for uint32_t. No claim about unpacking arbitrary bytes. *)
Definition fmt8_digits_def:
 (fmt8_digits 0 (x:num) = [x]) /\
 (fmt8_digits (SUC k) x =
   if x < 128 then [x]
   else (128 + x MOD 128)::fmt8_digits k (x DIV 128))
End
Definition fmt8_word_def:
 fmt8_word (w:num) =
   fmt8_digits 4 (2 * (w MOD 2147483648) + w DIV 2147483648)
End
Definition fmt8_pack_def:
 fmt8_pack ws =
   if EVERY (\w. w < (4294967296:num)) ws then SOME (FLAT (MAP fmt8_word ws))
   else NONE
End
Definition fmt8_bytes_def:
 fmt8_bytes frame nc insn = OPTION_BIND (fmt8_encode frame nc insn) fmt8_pack
End

Theorem fmt8_vectors:
 (let k = of_list [VSym S_const; VFix 64] in
  let ld = of_list [VSym (sym "float-load"); VFix 63; VFix 64; k] in
  let st = of_list [VSym (sym "float-store"); k; VFix 0; VFix 1] in
    fmt8_encode 65 65 ld = SOME [38;63;64;2147483712] /\
    fmt8_encode 65 65 st = SOME [39;2147483712;0;1] /\
    fmt8_bytes 65 65 ld = SOME [76;126;128;1;129;1] /\
    fmt8_bytes 65 65 st = SOME [78;129;1;0;2]) /\
 fmt8_pack [0;63;2147483648;4294967295] =
   SOME [0;126;1;255;255;255;255;15] /\
 fmt8_pack [4294967296] = NONE
Proof
 EVAL_TAC
QED

Theorem fmt8_rejections:
 let ld = VSym (sym "float-load") in
 let st = VSym (sym "float-store") in
 let z = VFix 0 in
 let bad = (\xs. fmt8_bytes 2 1 (of_list xs) = NONE) in
   bad [ld;z;z] /\ bad [st;z;z;z;z] /\
   bad [ld;VFix 64;z;z] /\ bad [st;z;z;VFix (-1)] /\
   bad [ld;z;VFix 2;z] /\ bad [st;VBool T;z;z] /\
   bad [st;z;of_list [VSym S_const; VFix 1];z] /\
   bad [ld;z;z;VPair (VSym S_const) z] /\
   fmt8_encode 2 1 (VPair ld z) = NONE
Proof
 EVAL_TAC
QED

val _ = export_theory();
