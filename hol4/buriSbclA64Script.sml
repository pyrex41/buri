open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory int_bitwiseTheory logrootTheory;
val _ = new_theory "buriSbclA64";

(* Preserve the Z operations even outside architectural widths. *)

Definition pow2_def:
 pow2 (n:int) = if n < 0 then (0:int) else 2 ** Num n
End
Definition ones_def:
 ones (n:int) = pow2 n - 1
End
Definition shiftl_def:
 shiftl (x:int) (n:int) = if n < 0 then x / pow2 (-n) else x * pow2 n
End
Definition shiftr_def:
 shiftr x (n:int) = shiftl x (-n)
End
Definition testbit_def:
 testbit x (n:int) = (0 <= n /\ int_bit (Num n) x)
End
Definition fld_def:
 fld w lo len = int_and (shiftr w lo) (ones len)
End
Definition sext_def:
 sext x n = if testbit x (n - 1) then x - pow2 n else x
End
Datatype:
 cond = CEQ | CNE | CCS | CCC | CMI | CPL | CVS | CVC | CHI | CLS | CGE | CLT | CGT | CLE | CAL | CNV
End
Definition cond_of_def:
 cond_of (c:int) =
  if c = 0 then CEQ else
  if c = 1 then CNE else
  if c = 2 then CCS else
  if c = 3 then CCC else
  if c = 4 then CMI else
  if c = 5 then CPL else
  if c = 6 then CVS else
  if c = 7 then CVC else
  if c = 8 then CHI else
  if c = 9 then CLS else
  if c = 10 then CGE else
  if c = 11 then CLT else
  if c = 12 then CGT else
  if c = 13 then CLE else
  if c = 14 then CAL else CNV
End
Datatype:
 instr = ILogImm bool int int int int
 | IAddSubImm bool bool bool int int int
 | IAddSubReg bool bool bool int int int
 | ILogReg bool int int int int
 | ICcmpReg bool int int int cond
 | ICsel bool int int int cond
 | ITb bool int int int
 | IBcond cond int
 | IB int
 | ILdurb int int int
 | ILdrX int int int | IStrX int int int
 | ILdpX int int int int
 | IRet int
End
Definition replicate_def:
 (replicate e size 0 = (0:int)) /\
 (replicate e size (SUC k) = int_or (shiftl e (size * &k)) (replicate e size k))
End
Definition ror_def:
 ror x r size =
 int_and (int_or (shiftr x r) (shiftl x (size - r))) (ones size)
End
Definition bitmask_def:
 bitmask (datasize:int) (n:int) imms immr =
 let comb = n * 64 + (63 - imms) in
 if comb <= 0 then NONE else
 let len = &(LOG2 (Num comb)) in
 if len < 1 then NONE else
 let levels = ones len in
 if int_and imms levels = levels then NONE else
 let s = int_and imms levels in
 let r = int_and immr levels in
 let esize = pow2 len in
 if datasize < esize then NONE else
 SOME (replicate (ror (ones (s + 1)) r esize) esize (Num (datasize / esize)))
End
Definition decode_def:
 decode w =
 let sf = testbit w 31 in
 let rd = fld w 0 5 in let rn = fld w 5 5 in let rm = fld w 16 5 in
 if fld w 23 6 = 36 then
   (if ~ sf /\ testbit w 22 then NONE else
    case bitmask (if sf then 64 else 32) (fld w 22 1) (fld w 10 6) (fld w 16 6) of
   SOME imm => SOME (ILogImm sf (fld w 29 2) rd rn imm) | NONE => NONE)
 else if fld w 23 6 = 34 then
   SOME (IAddSubImm sf (testbit w 30) (testbit w 29) rd rn
                    (shiftl (fld w 10 12) (12 * fld w 22 1)))
 else if (fld w 24 5 = 11) /\ ~ (testbit w 21) then
   (if (fld w 22 2 = 0) /\ (fld w 10 6 = 0)
    then SOME (IAddSubReg sf (testbit w 30) (testbit w 29) rd rn rm) else NONE)
 else if fld w 24 5 = 10 then
   (if (fld w 22 2 = 0) /\ ~ (testbit w 21) /\ (fld w 10 6 = 0)
    then SOME (ILogReg sf (fld w 29 2) rd rn rm) else NONE)
 else if (fld w 21 8 = 210) /\ testbit w 29 /\ ~ (testbit w 11) /\ ~ (testbit w 10)
         /\ ~ (testbit w 4) then
   (if testbit w 30 then SOME (ICcmpReg sf rn rm (fld w 0 4) (cond_of (fld w 12 4))) else NONE)
 else if (fld w 21 8 = 212) /\ ~ (testbit w 30) /\ ~ (testbit w 29) /\ (fld w 10 2 = 0) then
   SOME (ICsel sf rd rn rm (cond_of (fld w 12 4)))
 else if fld w 25 6 = 27 then
   SOME (ITb (testbit w 24) rd (fld w 31 1 * 32 + fld w 19 5) (sext (fld w 5 14) 14))
 else if (fld w 24 8 = 84) /\ ~ (testbit w 4) then
   SOME (IBcond (cond_of (fld w 0 4)) (sext (fld w 5 19) 19))
 else if fld w 26 6 = 5 then SOME (IB (sext (fld w 0 26) 26))
 else if (fld w 21 11 = 450) /\ (fld w 10 2 = 0) then SOME (ILdurb rd rn (sext (fld w 12 9) 9))
 else if fld w 22 10 = 997 then SOME (ILdrX rd rn (8 * fld w 10 12))
 else if fld w 22 10 = 996 then SOME (IStrX rd rn (8 * fld w 10 12))
 else if fld w 22 10 = 677 then SOME (ILdpX rd (fld w 10 5) rn (8 * sext (fld w 15 7) 7))
 else if (fld w 10 22 = 3512256) /\ (fld w 0 5 = 0) then SOME (IRet rn)
 else NONE
End
Definition decode_all_def:
 (decode_all [] = SOME []) /\
 (decode_all (w::ws) = case (decode w, decode_all ws) of
    (SOME i,SOME rest) => SOME (i::rest) | _ => NONE)
End
Datatype:
 state = <| regs : int -> int; fN : bool; fZ : bool; fC : bool; fV : bool |>
End
Definition regs_ok_def:
 regs_ok s = !r. 0 <= s.regs r /\ s.regs r < pow2 64
End
Definition width_def:
 width sf = if sf then (64:int) else 32
End
Definition trunc_def:
 trunc n (x:int) = if pow2 n = 0 then x else x % pow2 n
End
Definition sint_def:
 sint n x =
 let u = trunc n x in if u < pow2 (n - 1) then u else u - pow2 n
End
Definition rz_def:
 rz s r =
 if r = 31 then 0 else s.regs r
End
Definition setr_def:
 setr s r v = if r = 31 then s else s with regs := (\i. if i = r then v else s.regs i)
End
Definition setf_def:
 setf s n z c v = s with <| fN := n; fZ := z; fC := c; fV := v |>
End
(* Rocq quadruples associate left. Preserve that nesting for NZCV. *)
Definition awc_def:
 awc n x y c =
 let us = trunc n x + trunc n y + c in
 let ss = sint n x + sint n y + c in
 let r = trunc n us in
 (r, (((testbit r (n - 1), r = 0), r <> us), sint n r <> ss))
End
Definition addsub_def:
 addsub n sub x y =
 if sub then awc n x (ones n - trunc n y) 1 else awc n x y 0
End
Definition holds_def:
 holds s c = case c of
   CEQ => s.fZ | CNE => ~ (s.fZ) | CCS => s.fC | CCC => ~ (s.fC)
 | CMI => s.fN | CPL => ~ (s.fN) | CVS => s.fV | CVC => ~ (s.fV)
 | CHI => s.fC /\ ~ (s.fZ) | CLS => ~ (s.fC /\ ~ (s.fZ))
 | CGE => (s.fN = s.fV) | CLT => ~ ((s.fN = s.fV))
 | CGT => ~ (s.fZ) /\ (s.fN = s.fV) | CLE => ~ (~ (s.fZ) /\ (s.fN = s.fV))
 | CAL => T | CNV => T
End
Definition logop_def:
 logop (opc:int) a b =
 if opc = 1 then int_or a b else if opc = 2 then int_xor a b else int_and a b
End
(* Only the supported subset steps. Memory remains read-only. *)
Definition step_def:
 step (m:int -> int) i s : (state # int) option =
 case i of
   ILogImm sf opc rd rn imm =>
     let n = width sf in let r = trunc n (logop opc (rz s rn) imm) in
     if opc = 3 then SOME (setr (setf s (testbit r (n - 1)) (r = 0) F F) rd r, 1)
     else if rd = 31 then NONE else SOME (setr s rd r, 1)
 | IAddSubImm sf sub sf' rd rn imm =>
     if rn = 31 then NONE else
     let (r, (((nf, fz), fc), fv)) = addsub (width sf) sub (s.regs rn) imm in
     if sf' then SOME (setr (setf s nf fz fc fv) rd r, 1)
     else if rd = 31 then NONE else SOME (setr s rd r, 1)
 | IAddSubReg sf sub sf' rd rn rm =>
     let (r, (((nf, fz), fc), fv)) = addsub (width sf) sub (rz s rn) (rz s rm) in
     SOME (setr (if sf' then setf s nf fz fc fv else s) rd r, 1)
 | ILogReg sf opc rd rn rm =>
     let n = width sf in let r = trunc n (logop opc (rz s rn) (rz s rm)) in
     SOME (setr (if opc = 3 then setf s (testbit r (n - 1)) (r = 0) F F else s) rd r, 1)
 | ICcmpReg sf rn rm nzcv c =>
     if holds s c then
       let (_, (((nf, fz), fc), fv)) = addsub (width sf) T (rz s rn) (rz s rm) in SOME (setf s nf fz fc fv, 1)
     else SOME (setf s (testbit nzcv 3) (testbit nzcv 2) (testbit nzcv 1) (testbit nzcv 0), 1)
 | ICsel sf rd rn rm c =>
     SOME (setr s rd (trunc (width sf) (if holds s c then rz s rn else rz s rm)), 1)
 | ITb nz rt b off => SOME (s, if testbit (rz s rt) b = nz then off else 1)
 | IBcond c off => SOME (s, if holds s c then off else 1)
 | IB off => SOME (s, off)
 | ILdurb rt rn simm =>
     if rn = 31 then NONE else SOME (setr s rt (m (trunc 64 (s.regs rn + simm)) % 256), 1)
 | _ => NONE
End
Definition nth_z_def:
 (nth_z [] (k:int) = NONE) /\
 (nth_z (x::xs) k = if k = 0 then SOME x else nth_z xs (k - 1))
End
Definition run_def:
 (run 0 m p pc s = NONE) /\
 (run (SUC f) m p pc s =
   if pc = &(LENGTH p) then SOME s else if pc < 0 then NONE else
   case nth_z p pc of NONE => NONE
   | SOME i => (case step m i s of
       SOME (s',d) => run f m p (pc + d) s' | NONE => NONE))
End
Definition run_words_def:
 run_words fuel m ws s =
 case decode_all ws of SOME p => run fuel m p 0 s | NONE => NONE
End
Definition as_r_def:
 as_r n sub x y =
 FST (addsub n sub x y)
End
Definition as_n_def:
 as_n n sub x y =
 FST (FST (FST (SND (addsub n sub x y))))
End
Definition as_z_def:
 as_z n sub x y =
 SND (FST (FST (SND (addsub n sub x y))))
End
Definition as_c_def:
 as_c n sub x y =
 SND (FST (SND (addsub n sub x y)))
End
Definition as_v_def:
 as_v n sub x y =
 SND (SND (addsub n sub x y))
End
val goals = [
 ("trunc_small", ``!n x. 0 <= n ==> 0 <= x /\ x < pow2 n ==> trunc n x = x``),
 ("sub_flags_zc", ``!n a b. 1 <= n ==> 0 <= a /\ a < pow2 n ==> 0 <= b /\ b < pow2 n ==>
  let (_, (((_, z), c), _)) = addsub n T a b in z = (a = b) /\ c = (b <= a)``),
 ("sub_flags_nv", ``!n a b. 1 <= n ==> 0 <= a /\ a < pow2 (n - 1) ==> 0 <= b /\ b < pow2 (n - 1) ==>
  let (_, (((nf, _), _), fv)) = addsub n T a b in (nf = fv) = (b <= a)``),
 ("addsub_eta", ``!n sub x y. addsub n sub x y = (as_r n sub x y, (((as_n n sub x y, as_z n sub x y), as_c n sub x y), as_v n sub x y))``),
 ("as_r_add", ``!n x y. as_r n F x y = trunc n (trunc n x + trunc n y)``),
 ("as_r_sub", ``!n x y. 0 <= n ==> 0 <= x /\ x < pow2 n ==> 0 <= y /\ y < pow2 n ==> as_r n T x y = trunc n (x - y)``),
 ("as_z_sub", ``!n x y. 1 <= n ==> 0 <= x /\ x < pow2 n ==> 0 <= y /\ y < pow2 n ==> as_z n T x y = (x = y)``),
 ("as_c_sub", ``!n x y. 1 <= n ==> 0 <= x /\ x < pow2 n ==> 0 <= y /\ y < pow2 n ==> as_c n T x y = (y <= x)``),
 ("as_nv_sub", ``!n x y. 1 <= n ==> 0 <= x /\ x < pow2 (n - 1) ==> 0 <= y /\ y < pow2 (n - 1) ==>
  (as_n n T x y = as_v n T x y) = (y <= x)``),
 ("trunc_trunc", ``!n x. trunc n (trunc n x) = trunc n x``),
 ("trunc_rng", ``!n x. 0 <= n ==> 0 <= trunc n x /\ trunc n x < pow2 n``),
 ("sint_trunc", ``!n x. sint n (trunc n x) = sint n x``),
 ("addsub_trunc", ``!n sub x y. addsub n sub x y = addsub n sub (trunc n x) (trunc n y)``),
 ("as_z_t", ``!n x y. 1 <= n ==> as_z n T x y = (trunc n x = trunc n y)``),
 ("as_c_t", ``!n x y. 1 <= n ==> as_c n T x y = (trunc n y <= trunc n x)``),
 ("as_r_sub_t", ``!n x y. 0 <= n ==> as_r n T x y = trunc n (trunc n x - trunc n y)``),
 ("as_nv_t", ``!n x y. 1 <= n ==> trunc n x < pow2 (n - 1) ==> trunc n y < pow2 (n - 1) ==>
  (as_n n T x y = as_v n T x y) = (trunc n y <= trunc n x)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL SbclA64.SbclA64." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "SbclA64.SbclA64." goals;
val _ = export_theory();
