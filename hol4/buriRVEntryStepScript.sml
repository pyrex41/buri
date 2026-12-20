open HolKernel Parse boolLib bossLib arithmeticTheory wordsTheory;
open wordsLib;
val _ = new_theory "buriRVEntryStep";

Datatype:
 rv_entry_op = RVLoad num num word64
             | RVAddI num num word64
             | RVAndI num num word64
             | RVBranch bool num num word64
             | RVShiftR num num
             | RVShiftI num num num
             | RVAdd num num num
             | RVSub num num num
             | RVOr num num num
             | RVXor num num num
             | RVSltu num num num
             | RVJumpR num
End

Definition rv_field_def:
 rv_field (ins:word32) lo width =
   (w2n ins DIV (2 ** lo)) MOD (2 ** width)
End

Definition rv_signed_def:
 rv_signed width (x:num) : word64 =
   if x < 2 ** (width - 1) then n2w x else n2w x - n2w (2 ** width)
End

(* One little-endian instruction assembled into a word, zero-extended for C.
   Excludes compressed hints, including C.SRLI with zero shift. *)
Definition rv_decode_def:
 rv_decode (ins:word32) : (word64 # rv_entry_op) option =
   let f = rv_field ins in
   let rd = f 7 5; rs = f 15 5; rt = f 20 5; fn3 = f 12 3;
       opcode = f 0 7; compact = 8 + f 7 3 in
   if f 0 2 <> 3 then
     if f 16 16 <> 0 then NONE
     else if f 0 2 = 0 /\ f 13 3 = 3 then
       SOME (2w,RVLoad (8 + f 2 3) compact (n2w (8 * f 10 3 + 64 * f 5 2)))
     else if f 0 2 = 1 /\ f 13 3 = 2 /\ rd <> 0 then
       SOME (2w,RVAddI rd 0 (rv_signed 6 (32 * f 12 1 + f 2 5)))
     else if f 0 2 = 1 /\ f 13 3 = 4 /\ f 10 2 = 0 then
       let sh = 32 * f 12 1 + f 2 5 in
       if sh = 0 then NONE else SOME (2w,RVShiftR compact sh)
     else if f 0 2 = 1 /\ f 10 6 = 35 /\ f 5 2 = 0 then
       SOME (2w,RVSub compact compact (8 + f 2 3))
     else if f 0 2 = 2 /\ f 13 3 = 4 /\ rd <> 0 /\ f 2 5 <> 0 then
       (* C.MV uses x0 as the first operand, C.ADD reads rd. *)
       SOME (2w,RVAdd rd (if f 12 1 = 0 then 0 else rd) (f 2 5))
     else if f 0 2 = 2 /\ f 12 4 = 8 /\ f 2 5 = 0 /\ rd <> 0 then
       SOME (2w,RVJumpR rd)
     else NONE
   else
     let imm = rv_signed 12 (f 20 12) in
     if opcode = 3 /\ fn3 = 3 then SOME (4w,RVLoad rd rs imm)
     else if opcode = 19 /\ fn3 = 0 then SOME (4w,RVAddI rd rs imm)
     else if opcode = 19 /\ fn3 = 7 then SOME (4w,RVAndI rd rs imm)
     else if opcode = 19 /\ fn3 = 5 /\ f 26 6 = 0 then
       SOME (4w,RVShiftI rd rs (f 20 6))
     else if opcode = 51 /\ f 25 7 = 0 then
       if fn3 = 6 then SOME (4w,RVOr rd rs rt)
       else if fn3 = 4 then SOME (4w,RVXor rd rs rt)
       else if fn3 = 3 then SOME (4w,RVSltu rd rs rt)
       else NONE
     else if opcode = 99 /\ fn3 < 2 then
       SOME (4w,RVBranch (fn3 = 0) rs rt
         (rv_signed 13 (4096 * f 31 1 + 2048 * f 7 1 +
                        32 * f 25 6 + 2 * f 8 4)))
     else NONE
End

(* Caller supplies fetched instruction and successful little-endian LD
   observations. Only aligned reads with a SOME result can advance.
   NONE has no architectural trap interpretation. *)
Definition rv_step_def:
 rv_step (read64:word64 -> word64 option) ins (pc:word64) (regs:num -> word64) =
   let reg = (\i. if i = 0 then 0w else regs i) in
   if word_bit 0 pc then NONE else
   case rv_decode ins of
     NONE => NONE
   | SOME (len,instr) =>
       let write = (\d v. SOME (pc + len,\i. if i = d /\ i <> 0 then v else reg i)) in
       case instr of
         RVLoad d s off =>
           (let addr = reg s + off in
            if addr && 7w <> 0w then NONE else
            case read64 addr of NONE => NONE | SOME v => write d v)
       | RVAddI d s imm => write d (reg s + imm)
       | RVAndI d s imm => write d (reg s && imm)
       | RVBranch eq s t off =>
           SOME (pc + (if (reg s = reg t) = eq then off else len),reg)
       | RVShiftR d sh => write d (reg d >>> sh)
       | RVShiftI d s sh => write d (reg s >>> sh)
       | RVAdd d s t => write d (reg s + reg t)
       | RVSub d s t => write d (reg s - reg t)
       | RVOr d s t => write d (reg s || reg t)
       | RVXor d s t => write d (reg s ?? reg t)
       | RVSltu d s t => write d (if reg s <+ reg t then 1w else 0w)
       | RVJumpR s => SOME (reg s && (~~~1w),reg)
End

Theorem rv_entry_examples:
 rv_decode 0x4305w = SOME (2w,RVAddI 6 0 1w) /\
 rv_decode 0x00660463w = SOME (4w,RVBranch T 12 6 8w) /\
 rv_decode 0x23f00313w = SOME (4w,RVAddI 6 0 575w) /\
 rv_decode 0x0ff5f593w = SOME (4w,RVAndI 11 11 255w) /\
 rv_decode 0x03700313w = SOME (4w,RVAddI 6 0 55w) /\
 rv_decode 0x02659263w = SOME (4w,RVBranch F 11 6 36w) /\
 rv_decode 0x00b53583w = SOME (4w,RVLoad 11 10 11w) /\
 rv_decode 0x00f5b583w = SOME (4w,RVLoad 11 11 15w) /\
 rv_decode 0x00658663w = SOME (4w,RVBranch T 11 6 12w) /\
 rv_decode 0x0a400513w = SOME (4w,RVAddI 10 0 164w) /\
 rv_decode 0x00043303w = SOME (4w,RVLoad 6 8 0w) /\
 rv_decode 0x00659763w = SOME (4w,RVBranch F 11 6 14w) /\
 rv_decode 0x12400513w = SOME (4w,RVAddI 10 0 292w) /\
 rv_decode 0x6808w = SOME (2w,RVLoad 10 8 16w) /\
 rv_decode 0xffb50593w = SOME (4w,RVAddI 11 10 (-5w)) /\
 rv_decode 0x0075f293w = SOME (4w,RVAndI 5 11 7w) /\
 rv_decode 0x02029e63w = SOME (4w,RVBranch F 5 0 60w) /\
 rv_decode 0xffb53583w = SOME (4w,RVLoad 11 10 (-5w)) /\
 rv_decode 0x02658363w = SOME (4w,RVBranch T 11 6 38w) /\
 rv_decode 0x4309w = SOME (2w,RVAddI 6 0 2w) /\
 rv_decode 0x9181w = SOME (2w,RVShiftR 11 32) /\
 rv_decode 0x8302w = SOME (2w,RVJumpR 6) /\
 rv_decode 0x8002w = NONE /\ rv_decode 0xffffffffw = NONE
Proof
 EVAL_TAC
QED

Theorem rv_step_examples:
 (case rv_step (\a. if a = 24w then SOME 99w else NONE)
         0x6808w 16w (\i. 8w) of
    SOME (pc,r) => pc = 18w /\ r 10 = 99w /\ r 0 = 0w /\ r 8 = 8w
  | NONE => F) /\
 rv_step (\a. NONE) 0x6808w 16w (\i. 8w) = NONE /\
 rv_step (\a. SOME 99w) 0x6808w 16w (\i. 1w) = NONE /\
 (case rv_step (\a. NONE) 0x02029e63w 16w (\i. 1w) of
    SOME (pc,r) => pc = 76w | NONE => F) /\
 (case rv_step (\a. NONE) 0x8302w 16w (\i. 17w) of
    SOME (pc,r) => pc = 16w | NONE => F) /\
 (case rv_step (\a. NONE) 0x9181w 16w (\i. 0x8000000000000000w) of
    SOME (pc,r) => r 11 = 0x80000000w | NONE => F)
Proof
 EVAL_TAC
QED
Theorem rv_arithmetic_decodes:
 rv_decode 0x854aw = SOME (2w,RVAdd 10 0 18) /\
 rv_decode 0x6c0cw = SOME (2w,RVLoad 11 8 24w) /\
 rv_decode 0x00b56633w = SOME (4w,RVOr 12 10 11) /\
 rv_decode 0x00367293w = SOME (4w,RVAndI 5 12 3w) /\
 rv_decode 0x02029463w = SOME (4w,RVBranch F 5 0 40w) /\
 rv_decode 0x00b542b3w = SOME (4w,RVXor 5 10 11) /\
 rv_decode 0x952ew = SOME (2w,RVAdd 10 10 11) /\
 rv_decode 0x00b53e33w = SOME (4w,RVSltu 28 10 11) /\
 rv_decode 0x8d0dw = SOME (2w,RVSub 10 10 11) /\
 rv_decode 0x00554333w = SOME (4w,RVXor 6 10 5) /\
 rv_decode 0x03f35313w = SOME (4w,RVShiftI 6 6 63) /\
 rv_decode 0x01c34e33w = SOME (4w,RVXor 28 6 28) /\
 rv_decode 0x000e1763w = SOME (4w,RVBranch F 28 0 14w) /\
 rv_decode 0x892aw = SOME (2w,RVAdd 18 0 10) /\
 rv_decode 0x9002w = NONE /\ rv_decode 0x43f35313w = NONE
Proof
 EVAL_TAC
QED

Theorem rv_arithmetic_steps:
 (case rv_step (\a. NONE) 0x952ew 0w (\i. if i = 10 then -1w else 1w) of
    SOME (pc,r) => pc = 2w /\ r 10 = 0w | NONE => F) /\
 (case rv_step (\a. NONE) 0x8d0dw 0w (\i. if i = 10 then 0w else 1w) of
    SOME (pc,r) => r 10 = -1w | NONE => F) /\
 (case rv_step (\a. NONE) 0x854aw 0w (\i. n2w i) of
    SOME (pc,r) => r 10 = 18w | NONE => F) /\
 (case rv_step (\a. NONE) 0x00b53e33w 0w (\i. if i = 10 then 1w else -1w) of
    SOME (pc,r) => r 28 = 1w | NONE => F) /\
 (case rv_step (\a. NONE) 0x03f35313w 0w (\i. -1w) of
    SOME (pc,r) => r 6 = 1w | NONE => F) /\
 (case rv_step (\a. NONE) 0x00b56633w 0w (\i. n2w i) of
    SOME (pc,r) => r 12 = 11w | NONE => F) /\
 (case rv_step (\a. NONE) 0x00b542b3w 0w (\i. n2w i) of
    SOME (pc,r) => r 5 = 1w | NONE => F)
Proof
 EVAL_TAC
QED
val _ = export_theory ();
