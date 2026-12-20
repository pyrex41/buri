open HolKernel Parse boolLib bossLib arithmeticTheory integerTheory listTheory
     optionTheory numposrepTheory comparisonTheory;
val _ = new_theory "buriJitFloat";

(* IEEE binary64 bit-pattern model corresponding to rocq/JitFloat.v.  This is
   a definition port only.  The relation to the RV64 FPU model remains open. *)
Datatype:
 cls = CNan | CInf bool | CZero bool | CFin bool int int
End
Definition canonical_nan_def:
 canonical_nan = (9221120237041090560:num)
End
Definition pos_inf_def:
 pos_inf = (9218868437227405312:int)
End
Definition bitlen_def:
 bitlen z = if z <= 0 then 0 else int_of_num (LOG 2 (Num z)) + 1
End
(* Rocq truncates signed division toward zero and clamps Z.to_N. *)
Definition zquot_def:
 zquot (a:int) (b:int) = if b = 0 then 0 else
   let q = ABS a / ABS b in if (a < 0) <> (b < 0) then -q else q
End
Definition to_nat_def:
 to_nat (z:int) = if z < 0 then 0 else Num z
End
Definition with_sign_def:
 with_sign neg z = to_nat (if neg then z + 9223372036854775808 else z)
End
Definition classify_def:
 classify b = let neg = ODD (b DIV (2 EXP 63)) in
   let ex = (b DIV (2 EXP 52)) MOD 2048 in
   let frac = b MOD 4503599627370496 in
   if ex = 2047 then if frac = 0 then CInf neg else CNan
   else if ex = 0 then if frac = 0 then CZero neg else CFin neg (&frac) (-1074)
   else CFin neg (&(frac + 4503599627370496)) (&ex - 1075)
End
Definition encode_def:
 encode neg mant e = let m = if mant = 9007199254740992 then 4503599627370496 else mant in
   let ee = if mant = 9007199254740992 then e + 1 else e in
   if m = 0 then with_sign neg 0
   else if m < 4503599627370496 then with_sign neg m
   else let field = ee + 1075 in
     if field >= 2047 then with_sign neg pos_inf
     else with_sign neg ((field * 4503599627370496) + (m % 4503599627370496))
End
Definition snum_def:
 snum neg m = if neg then -m else m
End
Definition round_scaled_def:
 round_scaled neg (q:int) (e:int) sticky = let d = let a=bitlen q - 53 in let b=-1074-e in if a<b then b else a in
   if d <= 0 then encode neg (q * int_of_num (2 EXP (Num (-d)))) (e + d)
   else let mant = q / int_of_num (2 EXP (Num d)) in
     let rest = q - mant * int_of_num (2 EXP (Num d)) in
     let half = int_of_num (2 EXP (Num (d - 1))) in
     let up = if half < rest then T else if rest < half then F else if sticky then T else ODD (Num (ABS mant)) in
     encode neg (if up then mant + 1 else mant) (e + d)
End
Definition of_ratio_def:
 of_ratio neg (num:int) (den:int) = if num <= 0 then with_sign neg 0 else
   let sh = 60 + bitlen den - bitlen num in
   let n' = if 0 <= sh then num * int_of_num (2 EXP (Num sh)) else num in
   let d' = if 0 <= sh then den else den * int_of_num (2 EXP (Num (-sh))) in
   let q = zquot n' d' in round_scaled neg q (-sh) (n' - q*d' <> 0)
End
Definition of_Z_def:
 of_Z z = if z = 0 then 0 else of_ratio (z < 0) (ABS z) 1
End
Definition sum_exact_def:
 sum_exact n1 m1 e1 n2 m2 e2 = let e = if e1 < e2 then e1 else e2 in
   (snum n1 m1 * int_of_num (2 EXP (Num (e1-e))) + snum n2 m2 * int_of_num (2 EXP (Num (e2-e))),e)
End
Definition of_scaled_def:
 of_scaled z e zero_neg = if z = 0 then with_sign zero_neg 0 else
   if 0 <= e then of_ratio (z < 0) (ABS z * int_of_num (2 EXP (Num e))) 1
   else of_ratio (z < 0) (ABS z) (int_of_num (2 EXP (Num (-e))))
End
Definition add_def:
 add a b = case classify a, classify b of
   CNan,_ => canonical_nan | _,CNan => canonical_nan
 | CInf x,CInf y => if x=y then a else canonical_nan
 | CInf _,_ => a | _,CInf _ => b
 | CZero x,CZero y => with_sign (x /\ y) 0
 | CZero _,_ => b | _,CZero _ => a
 | CFin n1 m1 e1,CFin n2 m2 e2 => let (z,e) = sum_exact n1 m1 e1 n2 m2 e2 in of_scaled z e F
End
Definition negate_def:
 negate b = if ODD (b DIV (2 EXP 63)) then b - 2 EXP 63 else b + 2 EXP 63
End
Definition sub_def:
 sub a b = case classify b of CNan => canonical_nan | _ => add a (negate b)
End
Definition mul_def:
 mul a b = case classify a, classify b of
   CNan,_ => canonical_nan | _,CNan => canonical_nan | CInf _,CZero _ => canonical_nan | CZero _,CInf _ => canonical_nan
 | CInf x,CInf y => with_sign (x <> y) pos_inf | CInf x,CFin y _ _ => with_sign (x <> y) pos_inf
 | CFin x _ _,CInf y => with_sign (x <> y) pos_inf | CZero x,CZero y => with_sign (x <> y) 0
 | CZero x,CFin y _ _ => with_sign (x <> y) 0 | CFin x _ _,CZero y => with_sign (x <> y) 0
 | CFin n1 m1 e1,CFin n2 m2 e2 => of_scaled (snum (n1 <> n2) (m1*m2)) (e1+e2) F
End
Definition div_def:
 div a b = case classify a, classify b of
   CNan,_ => canonical_nan | _,CNan => canonical_nan | CInf _,CInf _ => canonical_nan | CZero _,CZero _ => canonical_nan
 | CInf x,CZero y => with_sign (x <> y) pos_inf | CInf x,CFin y _ _ => with_sign (x <> y) pos_inf | CFin x _ _,CZero y => with_sign (x <> y) pos_inf
 | CZero x,CInf y => with_sign (x <> y) 0 | CZero x,CFin y _ _ => with_sign (x <> y) 0 | CFin x _ _,CInf y => with_sign (x <> y) 0
 | CFin n1 m1 e1,CFin n2 m2 e2 => let e=e1-e2 in if 0<=e then of_ratio (n1<>n2) (m1*int_of_num (2 EXP (Num e))) m2 else of_ratio (n1<>n2) m1 (m2*int_of_num (2 EXP (Num (-e))))
End
Definition rank_def:
 rank c : (int # int # int) option = case c of CNan => NONE | CInf neg => SOME (if neg then -1 else 1,0,0)
 | CZero _ => SOME (0,0,0) | CFin neg m e => SOME (0,snum neg m,e)
End
Definition compare_def:
 compare a b = case rank (classify a), rank (classify b) of
  SOME (i1,m1,e1),SOME (i2,m2,e2) => if i1<>i2 then SOME (if i1<i2 then LESS else GREATER)
    else if i1=0 then let e=if e1<e2 then e1 else e2 in SOME (if m1*int_of_num (2 EXP (Num (e1-e))) < m2*int_of_num (2 EXP (Num (e2-e))) then LESS else if m1*int_of_num (2 EXP (Num (e1-e))) = m2*int_of_num (2 EXP (Num (e2-e))) then EQUAL else GREATER) else SOME EQUAL
 | _,_ => NONE
End
Definition lt_def:
 lt a b = (compare a b = SOME LESS)
End
Definition gt_def:
 gt a b = (compare a b = SOME GREATER)
End
Definition le_def:
 le a b = case compare a b of SOME LESS => T | SOME EQUAL => T | _ => F
End
Definition ge_def:
 ge a b = case compare a b of SOME GREATER => T | SOME EQUAL => T | _ => F
End
Definition eqv_def:
 eqv a b = (compare a b = SOME EQUAL)
End
Definition is_nan_def:
 is_nan b = (classify b = CNan)
End
Definition is_zero_def:
 is_zero b = case classify b of CZero _ => T | _ => F
End
Definition is_finite_def:
 is_finite b = case classify b of CNan => F | CInf _ => F | _ => T
End
Definition to_Z_exact_def:
 to_Z_exact b = case classify b of CZero _ => SOME 0
 | CFin neg m e => if 0<=e then SOME (snum neg (m*int_of_num (2 EXP (Num e))))
   else if m % int_of_num (2 EXP (Num (-e))) = 0 then SOME (snum neg (m / int_of_num (2 EXP (Num (-e))))) else NONE
 | _ => NONE
End
Definition ratio_def:
 ratio b = case classify b of CZero neg => SOME (neg,0,1)
 | CFin neg m e => SOME (neg,if 0<=e then m*int_of_num (2 EXP (Num e)) else m,if 0<=e then 1 else int_of_num (2 EXP (Num (-e))))
 | _ => NONE
End
Definition digits_of_def:
 (digits_of 0 z acc = acc) /\ (digits_of (SUC n) z acc = let a=to_nat (48 + (z - zquot z 10 * 10))::acc in if z<10 then a else digits_of n (z/10) a)
End
Definition z_digits_def:
 z_digits z = digits_of 40000 (ABS z) []
End
Definition z_text_def:
 z_text z = (if z<0 then [45] else []) ++ z_digits z
End
Definition pow10_def:
 pow10 n = if n < 0 then 0 else int_of_num (10 EXP (Num n))
End
Definition ascii_def:
 ascii s = MAP to_nat s
End
Definition dec_up_def:
 (dec_up 0 holds (x:int) = x) /\
 (dec_up (SUC f) holds x =
   if holds (x+1) then dec_up f holds (x+1) else x)
End
Definition dec_exp_def:
 dec_exp n d =
   let approx = zquot ((bitlen n - bitlen d) * 30103) 100000 in
   dec_up 8 (λx. if 0 <= x then d * pow10 x <= n else d <= n * pow10 (-x))
     (approx - 3)
End
Definition dec_round_def:
 dec_round n d p =
   let x = dec_exp n d in
   let s = x - p + 1 in
   let a = if 0 <= s then n else n * pow10 (-s) in
   let b = if 0 <= s then d * pow10 s else d in
   let q = zquot a b in
   let r = a - q*b in
   let u = if 2*r < b then q else if b < 2*r \/ ODD (Num (ABS q)) then q+1 else q in
   if u = pow10 p then (pow10 (p-1),x+1) else (u,x)
End
Definition reads_back_def:
 reads_back neg q x p =
   let s = x - p + 1 in
   if 0 <= s then of_ratio neg (q * pow10 s) 1 else of_ratio neg q (pow10 (-s))
End
Definition strip_zeros_def:
 (strip_zeros [] = ([]:num list)) /\
 (strip_zeros (c::t) = if c = 48 then strip_zeros t else c::t)
End
Definition rstrip_def:
 rstrip l = REVERSE (strip_zeros (REVERSE l))
End
Definition g_text_def:
 g_text q x p =
   let ds = z_digits q in
   if x < -4 \/ x >= p then
     let frac = rstrip (DROP 1 ds) in
     [if ds = [] then 48 else HD ds] ++ (if frac = [] then [] else 46::frac) ++
     [101] ++ z_text x
   else if x < 0 then
     [48;46] ++ REPLICATE (Num (-x-1)) 48 ++ rstrip ds
   else
     let n = Num (x+1) in
     let fp = rstrip (DROP n ds) in
     TAKE n ds ++ [46] ++ (if fp = [] then [48] else fp)
End
Definition format_real_def:
 format_real b = case classify b of
   CNan => ascii [43;110;97;110;46;48]
 | CInf neg => ascii [if neg then 45 else 43;105;110;102;46;48]
 | CZero neg => (if neg then [45] else []) ++ [48;46;48]
 | CFin neg m e =>
   let n = if 0 <= e then m * int_of_num (2 EXP (Num e)) else m in
   let d = if 0 <= e then 1 else int_of_num (2 EXP (Num (-e))) in
   let attempt = (λp. let (q,x) = dec_round n d p in
     if reads_back neg q x p = b then SOME (q,x,p) else NONE) in
   let (q,x,p) = (case attempt 15,attempt 16 of
       SOME r,_ => r | NONE,SOME r => r
     | NONE,NONE => let (a,y) = dec_round n d 17 in (a,y,17)) in
   (if neg then [45] else []) ++ g_text q x p
End
Definition scan_digits_def:
 (scan_digits [] (acc:int) (n:int) = (acc,n,[])) /\
 (scan_digits (c::t) acc n =
   if 48 <= c /\ c <= 57 then scan_digits t (acc*10 + int_of_num c - 48) (n+1)
   else (acc,n,c::t))
End
Definition parse_decimal_def:
 parse_decimal text exp10 =
   let (neg,t) = (case text of 45::t => (T,t) | 43::t => (F,t) | _ => (F,text)) in
   let (ip,k,t1) = scan_digits t 0 0 in
   let (mant,nf) = (case t1 of
       46::t2 => let (m,n,rest) = scan_digits t2 ip 0 in (m,n)
     | _ => (ip,0)) in
   let e = exp10 - nf in
   if mant = 0 then with_sign neg 0
   else if 0 <= e then of_ratio neg (mant * pow10 e) 1 else of_ratio neg mant (pow10 (-e))
End
val _ = export_theory();
