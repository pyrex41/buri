open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory int_bitwiseTheory logrootTheory
     buriJitBytecodeTheory buriJitMachineTheory buriJitEqualityTheory
     buriJitHashTheory;
val _ = new_theory "buriJitMemory";

(* rocq/JitBytecode.v, symbol_char through is_excluded. Symbol text uses
   binary_nat. Byte arrays and UTF-8 output use num. *)
Definition symbol_char_def:
 symbol_char c = MEM c (t "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789=-*/+_?$!@~.><&%'#\096")
End
Definition name_kind_def:
 name_kind (s:text) : int =
 case s of
   [] => 0
 | c::cs =>
   if cs = [] /\ MEM c (t "{}:;,") then 1
   else if MEM c (t "0123456789") then 0
   else if EVERY symbol_char s then
     (if MEM c (t "ABCDEFGHIJKLMNOPQRSTUVWXYZ") then 2 else 1)
   else 0
End

Definition replace_def:
 (replace n x [] = []) /\
 (replace 0 x (y::ys) = x::ys) /\
 (replace (SUC n) x (y::ys) = y::replace n x ys)
End
Definition le_read_def:
 (le_read [] = (0:num)) /\
 (le_read (b::bs) = b + 256 * le_read bs)
End
Definition le_bytes_def:
 (le_bytes 0 x = []) /\
 (le_bytes (SUC w) x = x MOD 256 :: le_bytes w (x DIV 256))
End
Definition splice_def:
 splice at_ src dst = TAKE at_ dst ++ src ++ DROP (at_ + LENGTH src) dst
End

(* Division by a positive power of two rounds down, as does Z.shiftr. *)
Definition word_of_def:
 word_of z = u64 (z * 4)
End
Definition of_word_def:
 of_word (w:int) =
 (if (w / 9223372036854775808) % 2 = 1 then w - 18446744073709551616 else w) / 4
End
Definition popc_def:
 (popc 0 (w:int) = (0:int)) /\
 (popc (SUC f) w = if w = 0 then 0 else w % 2 + popc f (w / 2))
End
Definition clz64_def:
 clz64 (w:int) = 63 - (if w <= 0 then 0 else int_of_num (LOG 2 (Num w)))
End
Definition ctz_go_def:
 (ctz_go 0 (w:int) (n:int) = n) /\
 (ctz_go (SUC f) w n = if w % 2 = 1 then n else ctz_go f (w / 2) (n + 1))
End

Definition vec_cells_def:
 vec_cells m l = case tget l m.m_heap of SOME (OVec c) => c | _ => []
End
Definition put_vec_def:
 put_vec m l c = set_heap m (tset l (OVec c) m.m_heap)
End
Definition dict_parts_def:
 dict_parts m d =
 case d of
   VVec l =>
    (case vec_cells m l of
       [tag; VFix n; VVec b] =>
        if n < 0 then NONE else
        let bs = vec_cells m b in
        let len = int_of_num (LENGTH bs) in
        if 0 < len /\ int_and len (len - 1) = 0
        then SOME (l,tag,n,b,bs) else NONE
     | _ => NONE)
 | _ => NONE
End
Definition bucket_index_def:
 bucket_index E m k len =
 let i = int_and (sj_hash E m.m_heap k) (int_of_num len - 1) in
 if i < 0 then 0 else Num i
End
Definition bucket_find_def:
 (bucket_find h k VNil = SOME NONE) /\
 (bucket_find h k (VPair (VPair kk vv) r) =
    case eq_val h eq_fuel kk k of
      EqT => SOME (SOME (kk,vv))
    | EqF => bucket_find h k r
    | _ => NONE) /\
 (bucket_find h k _ = NONE)
End

(* The reader preserves every single byte, including 128 through 255. *)
Definition utf8_of_def:
 utf8_of (z:int) =
 if z < 0 \/ 1114111 < z \/ (55296 <= z /\ z <= 57343) then NONE else
 let n = Num z in
 let cont = (\d. 128 + (n DIV d) MOD 64) in
 if n <= 255 then SOME [n]
 else if n <= 2047 then SOME [192 + n DIV 64; cont 1]
 else if n <= 65535 then SOME [224 + n DIV 4096; cont 64; cont 1]
 else SOME [240 + n DIV 262144; cont 4096; cont 64; cont 1]
End
Definition bytes_of_def:
 bytes_of m l = case tget l m.m_heap of SOME (OBytes b) => b | _ => []
End
Definition put_bytes_def:
 put_bytes m l b = set_heap m (tset l (OBytes b) m.m_heap)
End
Definition allocates_def:
 allocates p = MEM p
  [PAdd; PSub; PMul; PDiv; PCons; PCn; PTlstr; PStr; PAbsvector; PFilledVector;
   PAbsvector3; PAppend; PBytesNew; PStringBytes; PBytesString; PDictPut;
   PDictEntries; PDecimal; PPos; PNString; PGetTime; POpen; PReadFile]
End
Definition is_excluded_def:
 is_excluded p = MEM p
  [PMarkToplevel; PTraceText; PBacktrace; PSaveExecutable; PThread; PForeign;
   PPointerKind; PPointerAddress; PBytesPointer; PPointerString;
   PPointerBytes; PErrno; PCErrno; PPointerKill; PS32; PS64; PF32; PF64;
   PSetS32; PSetS64; PSetF32; PSetF64; PPointerSized; PSetPointer;
   PPointerGuard; PPointerOwner; PPointersDead; PPointerReadOnly]
End
val _ = export_theory();
