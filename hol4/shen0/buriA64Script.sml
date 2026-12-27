(* Bit-accurate ARM64 (AArch64) instruction AST, decoder, and operational
   semantics for the instruction subset emitted by shen-jit v0.23's
   tools/shen0/lib/encode-arm.shen0. *)
open HolKernel Parse boolLib bossLib;
open wordsTheory integerTheory integer_wordTheory optionTheory arithmeticTheory;

val _ = new_theory "buriA64";

(* --- Processor state --- *)

Datatype:
  a64_flags = <|
    nf : bool;
    zf : bool;
    cf : bool;
    vf : bool
  |>
End

Datatype:
  a64_state = <|
    regs  : word5 -> word64;
    sp    : word64;
    pc    : word64;
    flags : a64_flags;
    mem   : word64 -> word8
  |>
End

(* --- Instruction AST --- *)

Datatype:
  a64_alu_op =
    A64Add
  | A64Sub
  | A64Cmp
  | A64Mul
  | A64And
  | A64Orr
  | A64Eor
  | A64Lslv
  | A64Lsrv
  | A64Asrv
  | A64Rorv
  | A64Sdiv
  | A64Udiv
End

Type word19 = “:19 word”;
Type word21 = “:21 word”;
Type word26 = “:26 word”;
Type word7 = “:7 word”;
Type word9 = “:9 word”;

Datatype:
  a64_instr =
    A64Movz bool word5 word16 word2
  | A64Movk bool word5 word16 word2
  | A64Csinc bool word5 word5 word5 word4
  | A64LdrUoff bool word5 word5 word12
  | A64StrUoff bool word5 word5 word12
  | A64Adr word5 word21
  | A64Cbz bool word5 word19
  | A64Cbnz bool word5 word19
  | A64B word26
  | A64Bl word26
  | A64AluReg bool a64_alu_op word5 word5 word5
  | A64Msub bool word5 word5 word5 word5
  | A64Ret word5
  | A64Smulh word5 word5 word5
  | A64CmpAsr word5 word5 word6
  | A64BCond word4 word19
  | A64Brk word16
  | A64AddsReg word5 word5 word5
  | A64SubsReg word5 word5 word5
  | A64StpPre word5 word5 word5 word7
  | A64LdpPost word5 word5 word5 word7
  | A64StrPre word5 word5 word9
  | A64AddImm word5 word5 word12
End

(* --- Decoder (32-bit instruction word -> a64_instr option) --- *)

Definition a64_decode_dp2_op_def:
  a64_decode_dp2_op (op6:word6) =
    if op6 = 2w then SOME A64Udiv
    else if op6 = 3w then SOME A64Sdiv
    else if op6 = 8w then SOME A64Lslv
    else if op6 = 9w then SOME A64Lsrv
    else if op6 = 10w then SOME A64Asrv
    else if op6 = 11w then SOME A64Rorv
    else NONE
End

Definition a64_decode_def:
  a64_decode (w:word32) : a64_instr option =
    let sf    = word_bit 31 w in
    let rd    = ((4 >< 0) w : word5) in
    let rn    = ((9 >< 5) w : word5) in
    let rm    = ((20 >< 16) w : word5) in
    let ra    = ((14 >< 10) w : word5) in
    let cond  = ((15 >< 12) w : word4) in
    let hw    = ((22 >< 21) w : word2) in
    let imm12 = ((21 >< 10) w : word12) in
    let imm16 = ((20 >< 5) w : word16) in
    let imm19 = ((23 >< 5) w : 19 word) in
    let immlo = ((30 >< 29) w : word2) in
    let imm21 = ((imm19 @@ immlo) : 21 word) in
    let imm26 = ((25 >< 0) w : 26 word) in
    (* RET Xn: 1101 0110 0101 1111 0000 00 Rn 00000 *)
    if (w && 0xFFFFFC1Fw) = 0xD65F0000w then
      SOME (A64Ret rn)
    (* B imm26: 0001 01 imm26 *)
    else if (w && 0xFC000000w) = 0x14000000w then
      SOME (A64B imm26)
    (* BL imm26: 1001 01 imm26 *)
    else if (w && 0xFC000000w) = 0x94000000w then
      SOME (A64Bl imm26)
    (* ADR Xd, imm21: 0 immlo 10000 immhi Rd *)
    else if (w && 0x9F000000w) = 0x10000000w then
      SOME (A64Adr rd imm21)
    (* CBZ Wt/Xt, imm19: sf 0110100 imm19 Rt *)
    else if (w && 0x7F000000w) = 0x34000000w then
      SOME (A64Cbz sf rd imm19)
    (* CBNZ Wt/Xt, imm19: sf 0110101 imm19 Rt *)
    else if (w && 0x7F000000w) = 0x35000000w then
      SOME (A64Cbnz sf rd imm19)
    (* MOVZ Wd/Xd, #imm16, LSL #(hw*16): sf 10100101 hw imm16 Rd *)
    else if (w && 0x7F800000w) = 0x52800000w then
      SOME (A64Movz sf rd imm16 hw)
    (* MOVK Wd/Xd, #imm16, LSL #(hw*16): sf 11100101 hw imm16 Rd *)
    else if (w && 0x7F800000w) = 0x72800000w then
      SOME (A64Movk sf rd imm16 hw)
    (* CSINC Wd/Xd, Wn/Xn, Wm/Xm, cond: sf 0011010100 Rm cond 01 Rn Rd *)
    else if (w && 0x7FE00C00w) = 0x1A800400w then
      SOME (A64Csinc sf rd rn rm cond)
    (* LDR (unsigned offset, 32/64-bit): 1 sf 11100101 imm12 Rn Rt *)
    else if (w && 0xBFC00000w) = 0xB9400000w then
      SOME (A64LdrUoff (word_bit 30 w) rd rn imm12)
    (* STR (unsigned offset, 32/64-bit): 1 sf 11100100 imm12 Rn Rt *)
    else if (w && 0xBFC00000w) = 0xB9000000w then
      SOME (A64StrUoff (word_bit 30 w) rd rn imm12)
    (* ADD (shifted register, LSL #0): sf 0001011000 Rm 000000 Rn Rd *)
    else if (w && 0x7FE0FC00w) = 0x0B000000w then
      SOME (A64AluReg sf A64Add rd rn rm)
    (* SUB (shifted register, LSL #0): sf 1001011000 Rm 000000 Rn Rd *)
    else if (w && 0x7FE0FC00w) = 0x4B000000w then
      SOME (A64AluReg sf A64Sub rd rn rm)
    (* SUBS/CMP (shifted register, LSL #0): sf 1101011000 Rm 000000 Rn Rd *)
    else if (w && 0x7FE0FC00w) = 0x6B000000w then
      SOME (A64AluReg sf A64Cmp rd rn rm)
    (* AND (shifted register, LSL #0): sf 0001010000 Rm 000000 Rn Rd *)
    else if (w && 0x7FE0FC00w) = 0x0A000000w then
      SOME (A64AluReg sf A64And rd rn rm)
    (* ORR (shifted register, LSL #0): sf 0101010000 Rm 000000 Rn Rd *)
    else if (w && 0x7FE0FC00w) = 0x2A000000w then
      SOME (A64AluReg sf A64Orr rd rn rm)
    (* EOR (shifted register, LSL #0): sf 1001010000 Rm 000000 Rn Rd *)
    else if (w && 0x7FE0FC00w) = 0x4A000000w then
      SOME (A64AluReg sf A64Eor rd rn rm)
    (* MUL (alias of MADD with Ra = 31): sf 0011011000 Rm 0 11111 Rn Rd *)
    else if (w && 0x7FE0FC00w) = 0x1B007C00w then
      SOME (A64AluReg sf A64Mul rd rn rm)
    (* MSUB: sf 0011011000 Rm 1 Ra Rn Rd *)
    else if (w && 0x7FE08000w) = 0x1B008000w then
      SOME (A64Msub sf rd rn rm ra)
    (* Data-processing (2 source): sf 0011010110 Rm op6 Rn Rd *)
    else if (w && 0x7FE00000w) = 0x1AC00000w then
      OPTION_MAP (λop. A64AluReg sf op rd rn rm)
                 (a64_decode_dp2_op ((15 >< 10) w : word6))
    (* SMULH Xd, Xn, Xm: 1001 1011 010 Rm 0 11111 Rn Rd *)
    else if (w && 0xFFE0FC00w) = 0x9B407C00w then
      SOME (A64Smulh rd rn rm)
    (* CMP Xn, Xm, ASR #imm6 (SUBS XZR, Xn, Xm, ASR #imm6): 1110 1011 100 Rm imm6 Rn 11111 *)
    else if (w && 0xFFE0001Fw) = 0xEB80001Fw then
      SOME (A64CmpAsr rn rm ((15 >< 10) w : word6))
    (* B.cond imm19: 0101 0100 imm19 0 cond *)
    else if (w && 0xFF000010w) = 0x54000000w then
      SOME (A64BCond ((3 >< 0) w : word4) imm19)
    (* BRK #imm16: 1101 0100 001 imm16 00000 *)
    else if (w && 0xFFE0001Fw) = 0xD4200000w then
      SOME (A64Brk imm16)
    (* ADDS Xd, Xn, Xm: 1010 1011 000 Rm 000000 Rn Rd *)
    else if (w && 0xFFE0FC00w) = 0xAB000000w then
      SOME (A64AddsReg rd rn rm)
    (* SUBS Xd, Xn, Xm: 1110 1011 000 Rm 000000 Rn Rd *)
    else if (w && 0xFFE0FC00w) = 0xEB000000w then
      SOME (A64SubsReg rd rn rm)
    (* STP Xt1, Xt2, [Xn, #imm7*8]! *)
    else if (w && 0xFFC00000w) = 0xA9800000w then
      SOME (A64StpPre rd ra rn ((21 >< 15) w : word7))
    (* LDP Xt1, Xt2, [Xn], #imm7*8 *)
    else if (w && 0xFFC00000w) = 0xA8C00000w then
      SOME (A64LdpPost rd ra rn ((21 >< 15) w : word7))
    (* STR Xt, [Xn, #imm9]! *)
    else if (w && 0xFFE00C00w) = 0xF8000C00w then
      SOME (A64StrPre rd rn ((20 >< 12) w : word9))
    (* ADD Xd|SP, Xn|SP, #imm12 *)
    else if (w && 0xFFC00000w) = 0x91000000w then
      SOME (A64AddImm rd rn imm12)
    else
      NONE
End

(* --- Register, flag, and little-endian memory helpers --- *)

Definition a64_read_reg_def:
  a64_read_reg (s:a64_state) (r:word5) : word64 =
    if r = 31w then 0w else s.regs r
End

Definition a64_read_base_def:
  a64_read_base (s:a64_state) (r:word5) : word64 =
    if r = 31w then s.sp else s.regs r
End

Definition a64_write_reg_def:
  a64_write_reg (s:a64_state) (r:word5) (v:word64) : a64_state =
    if r = 31w then s else s with regs := (r =+ v) s.regs
End

Definition a64_write_sized_def:
  a64_write_sized (s:a64_state) (sf:bool) (r:word5) (v:word64) : a64_state =
    a64_write_reg s r (if sf then v else v && 0xFFFFFFFFw)
End

Definition a64_load_le_def:
  a64_load_le (mem:word64 -> word8) (addr:word64) (n:num) : word64 =
    if n = 0 then 0w
    else w2w (mem addr) || (a64_load_le mem (addr + 1w) (n - 1) << 8)
End

Definition a64_store_le_def:
  a64_store_le (mem:word64 -> word8) (addr:word64) (v:word64) (n:num) : word64 -> word8 =
    if n = 0 then mem
    else a64_store_le ((addr =+ w2w v) mem) (addr + 1w) (v >>> 8) (n - 1)
End

Definition a64_cond_holds_def:
  a64_cond_holds (fl:a64_flags) (c:word4) : bool =
    let base = case w2n c DIV 2 of
                 0 => fl.zf
               | 1 => fl.cf
               | 2 => fl.nf
               | 3 => fl.vf
               | 4 => fl.cf ∧ ¬fl.zf
               | 5 => fl.nf = fl.vf
               | 6 => fl.nf = fl.vf ∧ ¬fl.zf
               | _ => T
    in
      if word_bit 0 c ∧ c <+ 14w then ¬base else base
End

Definition a64_sub_flags_def:
  a64_sub_flags (sf:bool) (a:word64) (b:word64) : a64_flags =
    if sf then
      let res = a - b in
        a64_flags
          (word_bit 63 res)
          (res = 0w)
          (b <=+ a)
          ((word_bit 63 a ≠ word_bit 63 b) ∧ (word_bit 63 res ≠ word_bit 63 a))
    else
      let a32 = (w2w a : word32) in
      let b32 = (w2w b : word32) in
      let res = a32 - b32 in
        a64_flags
          (word_bit 31 res)
          (res = 0w)
          (b32 <=+ a32)
          ((word_bit 31 a32 ≠ word_bit 31 b32) ∧ (word_bit 31 res ≠ word_bit 31 a32))
End

Definition a64_rotr_def:
  a64_rotr (sf:bool) (a:word64) (sh:num) : word64 =
    if sf then
      let k = sh MOD 64 in
        (a >>> k) || (a << ((64 - k) MOD 64))
    else
      let a32 = (w2w a : word32) in
      let k = sh MOD 32 in
        w2w ((a32 >>> k) || (a32 << ((32 - k) MOD 32)))
End

Definition a64_sdiv_val_def:
  a64_sdiv_val (sf:bool) (a:word64) (b:word64) : word64 =
    if sf then
      if b = 0w then 0w
      else if a = 0x8000000000000000w ∧ b = 0xFFFFFFFFFFFFFFFFw then a
      else word_quot a b
    else
      let a32 = (w2w a : word32) in
      let b32 = (w2w b : word32) in
      if b32 = (0w:word32) then 0w
      else if a32 = (0x80000000w:word32) ∧ b32 = (0xFFFFFFFFw:word32) then w2w a32
      else w2w (word_quot a32 b32)
End

Definition a64_udiv_val_def:
  a64_udiv_val (sf:bool) (a:word64) (b:word64) : word64 =
    if sf then
      if b = 0w then 0w else word_div a b
    else
      let a32 = (w2w a : word32) in
      let b32 = (w2w b : word32) in
      if b32 = (0w:word32) then 0w else w2w (word_div a32 b32)
End

Definition a64_movk_val_def:
  a64_movk_val (sf:bool) (old:word64) (imm16:word16) (hw:word2) : word64 =
    let sh = w2n hw * 16 in
    let mask = ~(0xFFFFw << sh) in
    let v = (old && mask) || ((w2w imm16 : word64) << sh) in
      if sf then v else v && 0xFFFFFFFFw
End

(* --- Operational step semantics --- *)

Definition a64_add_flags_def:
  a64_add_flags (a:word64) (b:word64) : a64_flags =
    let res = a + b in
      a64_flags
        (word_bit 63 res)
        (res = 0w)
        (w2n a + w2n b >= 2n ** 64)
        ((word_bit 63 a = word_bit 63 b) ∧ (word_bit 63 res ≠ word_bit 63 a))
End

Definition a64_smulh_val_def:
  a64_smulh_val (a:word64) (b:word64) : word64 =
    (i2w ((w2i a * w2i b) / (2i ** 64)) : word64)
End

Definition a64_step_def:
  a64_step (s:a64_state) (A64Movz sf rd imm16 hw) =
    (let v = (w2w imm16 : word64) << (w2n hw * 16) in
       a64_write_sized s sf rd v with pc := s.pc + 4w) ∧
  a64_step s (A64Movk sf rd imm16 hw) =
    (let old = a64_read_reg s rd in
       a64_write_sized s sf rd (a64_movk_val sf old imm16 hw) with pc := s.pc + 4w) ∧
  a64_step s (A64Csinc sf rd rn rm cond) =
    (let v = if a64_cond_holds s.flags cond
             then a64_read_reg s rn
             else a64_read_reg s rm + 1w in
       a64_write_sized s sf rd v with pc := s.pc + 4w) ∧
  a64_step s (A64LdrUoff sf rt rn imm12) =
    (let scale = if sf then 8 else 4 in
     let addr  = a64_read_base s rn + w2w imm12 * n2w scale in
     let v     = a64_load_le s.mem addr scale in
       a64_write_sized s sf rt v with pc := s.pc + 4w) ∧
  a64_step s (A64StrUoff sf rt rn imm12) =
    (let scale = if sf then 8 else 4 in
     let addr  = a64_read_base s rn + w2w imm12 * n2w scale in
     let v     = a64_read_reg s rt in
       s with <| mem := a64_store_le s.mem addr v scale;
                 pc  := s.pc + 4w |>) ∧
  a64_step s (A64Adr rd imm21) =
    (let target = s.pc + sw2sw imm21 in
       a64_write_reg s rd target with pc := s.pc + 4w) ∧
  a64_step s (A64Cbz sf rt imm19) =
    (let v = if sf then a64_read_reg s rt else a64_read_reg s rt && 0xFFFFFFFFw in
     let next_pc = if v = 0w then s.pc + (sw2sw imm19 << 2) else s.pc + 4w in
       s with pc := next_pc) ∧
  a64_step s (A64Cbnz sf rt imm19) =
    (let v = if sf then a64_read_reg s rt else a64_read_reg s rt && 0xFFFFFFFFw in
     let next_pc = if v ≠ 0w then s.pc + (sw2sw imm19 << 2) else s.pc + 4w in
       s with pc := next_pc) ∧
  a64_step s (A64B imm26) =
    (s with pc := s.pc + (sw2sw imm26 << 2)) ∧
  a64_step s (A64Bl imm26) =
    (a64_write_reg s 30w (s.pc + 4w) with pc := s.pc + (sw2sw imm26 << 2)) ∧
  a64_step s (A64AluReg sf op rd rn rm) =
    (let a = a64_read_reg s rn in
     let b = a64_read_reg s rm in
     let sh = if sf then w2n b MOD 64 else w2n b MOD 32 in
     let s1 =
       case op of
         A64Add  => a64_write_sized s sf rd (a + b)
       | A64Sub  => a64_write_sized s sf rd (a - b)
       | A64Cmp  => a64_write_sized s sf rd (a - b) with flags := a64_sub_flags sf a b
       | A64Mul  => a64_write_sized s sf rd (a * b)
       | A64And  => a64_write_sized s sf rd (a && b)
       | A64Orr  => a64_write_sized s sf rd (a || b)
       | A64Eor  => a64_write_sized s sf rd (a ?? b)
       | A64Lslv => a64_write_sized s sf rd (a << sh)
       | A64Lsrv => a64_write_sized s sf rd
                      (if sf then a >>> sh else w2w ((w2w a : word32) >>> sh))
       | A64Asrv => a64_write_sized s sf rd
                      (if sf then a >> sh else w2w ((w2w a : word32) >> sh))
       | A64Rorv => a64_write_sized s sf rd (a64_rotr sf a sh)
       | A64Sdiv => a64_write_sized s sf rd (a64_sdiv_val sf a b)
       | A64Udiv => a64_write_sized s sf rd (a64_udiv_val sf a b)
     in s1 with pc := s.pc + 4w) ∧
  a64_step s (A64Msub sf rd rn rm ra) =
    (let a = a64_read_reg s ra in
     let n = a64_read_reg s rn in
     let m = a64_read_reg s rm in
       a64_write_sized s sf rd (a - n * m) with pc := s.pc + 4w) ∧
  a64_step s (A64Ret rn) =
    (s with pc := a64_read_reg s rn) ∧
  a64_step s (A64Smulh rd rn rm) =
    (a64_write_reg s rd (a64_smulh_val (a64_read_reg s rn) (a64_read_reg s rm))
       with pc := s.pc + 4w) ∧
  a64_step s (A64CmpAsr rn rm sh) =
    (let a = a64_read_reg s rn in
     let b = a64_read_reg s rm >> w2n sh in
       s with <| flags := a64_sub_flags T a b; pc := s.pc + 4w |>) ∧
  a64_step s (A64BCond cond imm19) =
    (let next_pc = if a64_cond_holds s.flags cond
                   then s.pc + (sw2sw imm19 << 2)
                   else s.pc + 4w in
       s with pc := next_pc) ∧
  a64_step s (A64Brk imm16) = s ∧
  a64_step s (A64AddsReg rd rn rm) =
    (let a = a64_read_reg s rn in
     let b = a64_read_reg s rm in
     let fl = a64_add_flags a b in
       a64_write_reg s rd (a + b) with <| flags := fl; pc := s.pc + 4w |>) ∧
  a64_step s (A64SubsReg rd rn rm) =
    (let a = a64_read_reg s rn in
     let b = a64_read_reg s rm in
     let fl = a64_sub_flags T a b in
       a64_write_reg s rd (a - b) with <| flags := fl; pc := s.pc + 4w |>) ∧
  a64_step s (A64StpPre rt1 rt2 rn imm7) =
    (let addr = a64_read_base s rn + (sw2sw imm7 << 3) in
     let m1 = a64_store_le s.mem addr (a64_read_reg s rt1) 8 in
     let m2 = a64_store_le m1 (addr + 8w) (a64_read_reg s rt2) 8 in
     let s1 = if rn = 31w then s with sp := addr else a64_write_reg s rn addr in
       s1 with <| mem := m2; pc := s.pc + 4w |>) ∧
  a64_step s (A64LdpPost rt1 rt2 rn imm7) =
    (let addr = a64_read_base s rn in
     let v1 = a64_load_le s.mem addr 8 in
     let v2 = a64_load_le s.mem (addr + 8w) 8 in
     let naddr = addr + (sw2sw imm7 << 3) in
     let s1 = a64_write_reg (a64_write_reg s rt1 v1) rt2 v2 in
     let s2 = if rn = 31w then s1 with sp := naddr else a64_write_reg s1 rn naddr in
       s2 with pc := s.pc + 4w) ∧
  a64_step s (A64StrPre rt rn imm9) =
    (let addr = a64_read_base s rn + sw2sw imm9 in
     let m1 = a64_store_le s.mem addr (a64_read_reg s rt) 8 in
     let s1 = if rn = 31w then s with sp := addr else a64_write_reg s rn addr in
       s1 with <| mem := m1; pc := s.pc + 4w |>) ∧
  a64_step s (A64AddImm rd rn imm12) =
    (let v = a64_read_base s rn + w2w imm12 in
       if rd = 31w then s with <| sp := v; pc := s.pc + 4w |>
       else a64_write_reg s rd v with pc := s.pc + 4w)
End

(* --- Basic sanity lemmas on processor state --- *)

Theorem a64_read_xzr:
  ∀s. a64_read_reg s 31w = 0w
Proof
  simp[a64_read_reg_def]
QED

Theorem a64_write_xzr:
  ∀s v. a64_write_reg s 31w v = s
Proof
  simp[a64_write_reg_def]
QED

val _ = export_theory ();
