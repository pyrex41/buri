open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory int_bitwiseTheory buriJitFloatTheory buriJitBytecodeTheory
     buriJitMachineTheory;
val _ = new_theory "buriJitHash";

(* rocq/JitBytecode.v, u64 through sj_hash. Integer division by 2^33
   implements arithmetic right shift, including on negative inputs. *)
Definition u64_def:
 u64 z = int_and z 18446744073709551615
End
Definition mix_def:
 mix x =
 let a = int_xor x (x / 8589934592) in
 let b = u64 (a * 18397679294719823053) in
 let c = int_xor b (b / 8589934592) in
 let d = u64 (c * 14181476777654086739) in
 int_xor d (d / 8589934592)
End
Definition special_word_def:
 special_word (n:int) = n * 8 + 2
End

(* recur is hash_go at the predecessor fuel. *)
Definition hash_combine_def:
 hash_combine recur acc x budget =
 let (r,b) = recur x budget in (mix (int_xor acc r),b)
End
Definition hash_walk_def:
 (hash_walk recur 0 x acc (budget:int) = (acc,budget)) /\
 (hash_walk recur (SUC fl) x acc budget =
  case x of
    VPair a d =>
      if budget <= 0 then hash_combine recur acc x budget
      else let (acc',b) = hash_combine recur acc a budget in
           hash_walk recur fl d acc' b
  | _ => hash_combine recur acc x budget)
End
Definition hash_step_def:
 hash_step E h recur v (remaining:int) =
 let budget = remaining - 1 in
 if budget < 0 then (0,budget) else
 case v of
   VFix z => (mix (u64 z),budget)
 | VReal bits =>
   (case to_Z_exact bits of
      SOME z => if ABS z < 9200000000000000000 then (mix (u64 z),budget)
                else (mix (&bits),budget)
    | NONE => (mix (&bits),budget))
 | VSym s => (E.e_hash (text_of_sym s),budget)
 | VPair _ _ => hash_walk recur 300 v 112 budget
 | VStr s => (E.e_hash s,budget)
 | VBytes l => (case tget l h of SOME (OBytes bs) => (E.e_hash (MAP binary_of_num bs),budget)
                                 | _ => (0,budget))
 | VVec l => (case tget l h of
                SOME (OVec cells) =>
                  FOLDL (\st c. let (acc,b) = st in
                           if b <= 0 then st else hash_combine recur acc c b)
                        (118,budget) cells
              | _ => (0,budget))
 | VNil => (mix (special_word 0),budget)
 | VBool flag => (mix (special_word (if flag then 2 else 1)),budget)
 | VCleared => (mix (special_word 3),budget)
 | VPvar off => (mix (off * 256 + 250),budget)
 | VClo _ => (mix 80,budget)
 | VExn _ => (mix 10,budget)
 | VStream _ => (mix 9,budget)
End
Definition hash_go_def:
 (hash_go E h 0 = (\v budget. (0,budget))) /\
 (hash_go E h (SUC f) = hash_step E h (hash_go E h f))
End
Definition sj_hash_def:
 sj_hash E h v = FST (hash_go E h 300 v 256)
End

val _ = export_theory();
