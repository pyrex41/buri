open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory int_bitwiseTheory comparisonTheory
     buriJitBytecodeTheory buriJitFloatTheory buriJitMachineTheory
     buriJitEqualityTheory buriJitHashTheory buriJitDisplayTheory
     buriJitLoaderTheory buriJitMemoryTheory;
val _ = new_theory "buriJitPrimitives";

(* rocq/JitBytecode.v 846-1285. Lift local recursive functions and
   dispatch by opcode before matching the argument list. *)
Definition prim_pos_def:
 (prim_pos XH = 1:num) /\
 (prim_pos (XO p) = 2 * prim_pos p) /\
 (prim_pos (XI p) = 2 * prim_pos p + 1)
End
Definition num_of_binary_def:
 (num_of_binary NZero = 0) /\
 (num_of_binary (NPos p) = prim_pos p)
End
Definition prim_nth_def:
 prim_nth xs i = if i < LENGTH xs then SOME (EL i xs) else NONE
End
Definition prim_rem_def:
 prim_rem x y = x - zquot x y * y
End
Definition prim_shl_def:
 prim_shl (x:int) (y:int) = x * int_of_num (2 EXP (Num y))
End
Definition prim_shr_def:
 prim_shr (x:int) (y:int) = x / int_of_num (2 EXP (Num y))
End
Definition prim_split_def:
 (prim_split [] acc = (REVERSE acc,0:int)) /\
 (prim_split (c::r) acc =
   if c = 101 then
     let (neg,ds) = case r of 45::q => (T,q) | 43::q => (F,q) | _ => (F,r) in
     let (v,k,rest) = scan_digits ds 0 0 in
     (REVERSE acc,if neg then -v else v)
   else prim_split r (c::acc))
End
Definition prim_put_in_def:
 prim_put_in m k v c =
   (case c of  VPair (VPair kk vv) r =>
         (case eq_val (m.m_heap) eq_fuel kk k of  EqT => VPair (VPair kk v) r | _ => VPair (VPair kk vv) (prim_put_in m k v r) )
       | x => x )
End
Definition prim_grow_def:
 prim_grow E m len cl acc =
   (case cl of  VPair (VPair kk vv) r =>
               let j = bucket_index E m kk len in
               let cur = (case prim_nth acc j of SOME x => x | NONE => VNil ) in
               prim_grow E m len r (replace j (VPair (VPair kk vv) cur) acc)
             | _ => acc )
End
Definition prim_rm_def:
 prim_rm m k c =
   (case c of  VPair (VPair kk vv) r =>
         (case eq_val (m.m_heap) eq_fuel kk k of  EqT => r | _ => VPair (VPair kk vv) (prim_rm m k r) )
       | x => x )
End
Definition prim_walk_def:
 prim_walk c acc =
   (case c of  VPair (VPair kk vv) r => prim_walk  r (VPair (VPair kk vv) acc) | _ => acc )
End
Definition prim_deref_def:
 prim_deref m d b mark fuel x =
   (case fuel of  0 => MStuck RCyclic
     | SUC f => (case x of  VPvar off => (case b of  VVec l => (case prim_nth (vec_cells m l) (to_nat off) of  SOME bound => (case same bound mark of  SOME T => ret_to m d x
             | SOME F => prim_deref m d b mark f bound
             | NONE => MStuck RIdentity )
           | NONE => raise_v m "shen-jit.deref: ~S has no binding here" x )
         | _ => raise_v m "shen-jit.deref: ~S has no binding here" x )
       | _ => ret_to m d x ) )
End

Definition prim_PAdd_def:
 prim_PAdd m d p (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b] => if ~ (is_number a) then raise_v m "~S is not a number" a
   else if ~ (is_number b) then raise_v m "~S is not a number" b
   else if (case (p, b) of ( PDiv, VFix z) => $= z 0 | (PDiv, VReal r) => is_zero r | (_, _) => F )
   then raise_s m "division by zero"
   else (case (a, b) of ( VFix x, VFix y) =>
     (case p of  PDiv =>
       if ~ ($= (prim_rem x y) 0) then ret (VReal (buriJitFloat$div (of_Z x) (of_Z y)))
       else let r = zquot x y in if fix_fits r then ret (VFix r) else raise_s m "integer overflow"
     | _ =>
       let r = (case p of PAdd => (x + y) | PSub => (x - y) | _ => (x * y) ) in
       if fix_fits r then ret (VFix r) else raise_s m "integer overflow" )
   | (_, _) =>
     let x = number a in let y = number b in
     ret (VReal ((case p of PAdd => add x y | PSub => sub x y | PMul => mul x y | _ => buriJitFloat$div x y ))) )
   | _ => MStuck RArgs
End

Definition prim_PLt_def:
 prim_PLt m d p (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a; b] => if ~ (is_number a) then raise_v m "~S is not a number" a
   else if ~ (is_number b) then raise_v m "~S is not a number" b
   else (case (a, b) of ( VFix x, VFix y) => isb ((case p of  PLt => $< x y | PGt => $> x y | PLe => $<= x y | _ => $>= x y ))
   | (VFix x, VReal r) => isb ((case (compare_fix_real x r, p) of ( SOME LESS, PLt) => T | (SOME LESS, PLe) => T | (SOME GREATER, PGt) => T | (SOME GREATER, PGe) => T | (SOME EQUAL, PLe) => T | (SOME EQUAL, PGe) => T | (_, _) => F ))
   | (VReal r, VFix y) => isb ((case (compare_fix_real y r, p) of ( SOME GREATER, PLt) => T | (SOME GREATER, PLe) => T | (SOME LESS, PGt) => T | (SOME LESS, PGe) => T | (SOME EQUAL, PLe) => T | (SOME EQUAL, PGe) => T | (_, _) => F ))
   | (_, _) =>
     let x = number a in let y = number b in
     isb ((case p of PLt => lt x y | PGt => gt x y | PLe => le x y | _ => ge x y )) )
   | _ => MStuck RArgs
End

Definition prim_PEq_def:
 prim_PEq m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a; b] => (case eq_val (m.m_heap) eq_fuel a b of  EqT => isb T | EqF => isb F
   | EqIdentity => MStuck RIdentity | EqCycle => MStuck RCyclic )
   | _ => MStuck RArgs
End

Definition prim_PNumberp_def:
 prim_PNumberp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a] => isb (is_number a)
   | _ => MStuck RArgs
End

Definition prim_PCollect_def:
 prim_PCollect m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [] => isb T
   | _ => MStuck RArgs
End

Definition prim_PCons_def:
 prim_PCons m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b] => ret (VPair a b)
   | _ => MStuck RArgs
End

Definition prim_PHd_def:
 prim_PHd m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [v] => (case v of VPair a _ => ret a | _ => raise_v m "hd: ~S is not a pair" v )
   | _ => MStuck RArgs
End

Definition prim_PTl_def:
 prim_PTl m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [v] => (case v of VPair _ b => ret b | _ => raise_v m "tl: ~S is not a pair" v )
   | _ => MStuck RArgs
End

Definition prim_PConsp_def:
 prim_PConsp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [v] => isb ((case v of VPair _ _ => T | _ => F ))
   | _ => MStuck RArgs
End

Definition prim_PStringp_def:
 prim_PStringp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [v] => isb ((case v of VStr _ => T | _ => F ))
   | _ => MStuck RArgs
End

Definition prim_PAbsvector_def:
 prim_PAbsvector m d (args:jitval list) =
   case args of
   [v] => (case v of  VFix n => if ($< n 0 \/ $<= 281474976710656 n) then raise_v m "absvector: ~S is not a valid length" v else
     let (l, m') = alloc m (OVec (REPLICATE (Num n) (VSym S_shen_fail_))) in ret_to m' d (VVec l)
   | _ => raise_v m "absvector: ~S is not a valid length" v )
   | _ => MStuck RArgs
End

Definition prim_PAbsvectorp_def:
 prim_PAbsvectorp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [v] => isb ((case v of VVec _ => T | _ => F ))
   | _ => MStuck RArgs
End

Definition prim_PGetAddress_def:
 prim_PGetAddress m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [v; i] => (case v of  VVec l => (case i of  VFix z => if $< z 0 then raise_v m "<-address: ~S is not a valid index" i else
       (case prim_nth (vec_cells m l) (Num z) of  SOME x => ret x | NONE => raise_v m "<-address: ~S is not a valid index" i )
     | _ => raise_v m "<-address: ~S is not a valid index" i )
   | _ => raise_v m "<-address: ~S is not an absvector" v )
   | _ => MStuck RArgs
End

Definition prim_PSetAddress_def:
 prim_PSetAddress m d (args:jitval list) =
   case args of
   [v; i; x] => (case v of  VVec l => (case i of  VFix z =>
       if $\/ ($< z 0) ($<= (LENGTH (vec_cells m l)) (Num z))
       then raise_v m "address->: ~S is not a valid index" i
       else ret_to (put_vec m l (replace (Num z) x (vec_cells m l))) d v
     | _ => raise_v m "address->: ~S is not a valid index" i )
   | _ => raise_v m "address->: ~S is not an absvector" v )
   | _ => MStuck RArgs
End

Definition prim_PSet_def:
 prim_PSet m d (args:jitval list) =
   case args of
   [a; b] => (case a of  VSym s => ret_to (set_globals m (tset s b (m.m_gval)) (m.m_gfun) (m.m_sealed) (m.m_seal_user)) d b
   | _ => raise_v m "set: ~S is not a symbol" a )
   | _ => MStuck RArgs
End

Definition prim_PValue_def:
 prim_PValue m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VSym s => (case tget s (m.m_gval) of  SOME VCleared => raise_v m "~S has no value" a | NONE => raise_v m "~S has no value" a
     | SOME v => ret v )
   | _ => raise_v m "value: ~S is not a symbol" a )
   | _ => MStuck RArgs
End

Definition prim_PSimpleError_def:
 prim_PSimpleError m d (args:jitval list) =
   case args of
   [a] => (case a of  VStr s => raise m s VCleared
   | _ => raise_v m "simple-error: ~S is not a string" a )
   | _ => MStuck RArgs
End

Definition prim_PErrorToString_def:
 prim_PErrorToString m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VExn l => (case tget l (m.m_heap) of  SOME (OExn msg v) => ret (VStr (exception_text (m.m_heap) msg v))
     | _ => MStuck RBadCode )
   | _ => raise_v m "error-to-string: ~S is not an exception" a )
   | _ => MStuck RArgs
End

Definition prim_PCn_def:
 prim_PCn m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b] => (case (a, b) of ( VStr x, VStr y) => ret (VStr (x ++ y))
   | (VStr _, _) => raise_v m "cn: ~S is not a string" b
   | (_, _) => raise_v m "cn: ~S is not a string" a )
   | _ => MStuck RArgs
End

Definition prim_PPos_def:
 prim_PPos m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b] => (case a of  VStr s => (case b of  VFix z => if $< z 0 then raise_v m "pos: ~S is not a valid index" b else
       (case prim_nth s (Num z) of  SOME c => ret (VStr [c]) | NONE => raise_v m "pos: ~S is not a valid index" b )
     | _ => raise_v m "pos: ~S is not a valid index" b )
   | _ => raise_v m "pos: ~S is not a string" a )
   | _ => MStuck RArgs
End

Definition prim_PTlstr_def:
 prim_PTlstr m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VStr (_ :: r) => ret (VStr r)
   | _ => raise_v m "tlstr: ~S is not a non-empty string" a )
   | _ => MStuck RArgs
End

Definition prim_PStr_def:
 prim_PStr m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => ret (VStr (to_string_atom a))
   | _ => MStuck RArgs
End

Definition prim_PNString_def:
 prim_PNString m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VFix z => (case utf8_of z of  SOME bs => ret (VStr (MAP binary_of_num bs))
     | NONE => raise_v m "n->string: ~S is not a byte or a Unicode scalar value" a )
   | _ => raise_v m "n->string: ~S is not a byte or a Unicode scalar value" a )
   | _ => MStuck RArgs
End

Definition prim_PStringN_def:
 prim_PStringN m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VStr (c :: _) => ret (VFix (int_of_num (num_of_binary c)))
   | _ => raise_v m "string->n: ~S is not a non-empty string" a )
   | _ => MStuck RArgs
End

Definition prim_PIntern_def:
 prim_PIntern m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VStr s => if $= s (t "true") then ret (VBool T)
               else if $= s (t "false") then ret (VBool F)
               else ret (VSym (sym_of_text s))
   | _ => raise_v m "intern: ~S is not a string" a )
   | _ => MStuck RArgs
End

Definition prim_PEvalKl_def:
 prim_PEvalKl m d (args:jitval list) =
   case args of
   [_] => raise_s m "eval-kl is lowered as a call to shen-jit.eval-kl"
   | _ => MStuck RArgs
End

Definition prim_PCharStreamp_def:
 prim_PCharStreamp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [_] => isb F
   | _ => MStuck RArgs
End

Definition prim_PReadUnitString_def:
 prim_PReadUnitString m d (args:jitval list) =
   case args of
   [_] => raise_s m "character streams are not supported"
   | _ => MStuck RArgs
End

Definition prim_PWriteString_def:
 prim_PWriteString m d (args:jitval list) =
   case args of
   [_; _] => raise_s m "character streams are not supported"
   | _ => MStuck RArgs
End

Definition prim_PInstall_def:
 prim_PInstall ptab m d (args:jitval list) =
   case args of
   [form] => install ptab m d form
   | _ => MStuck RArgs
End

Definition prim_PSymbolp_def:
 prim_PSymbolp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a] => isb ((case a of VSym _ => T | _ => F ))
   | _ => MStuck RArgs
End

Definition prim_PHash_def:
 prim_PHash E m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b] => (case b of  VFix n => if $<= n 0 then raise_v m "hash: ~S is not a valid bound" b else
     let h = prim_rem (sj_hash E (m.m_heap) a) n in ret (VFix (if $= h 0 then 1 else h))
   | _ => raise_v m "hash: ~S is not a valid bound" b )
   | _ => MStuck RArgs
End

Definition prim_PExit_def:
 prim_PExit m d (args:jitval list) =
   case args of
   [a] => (case a of  VFix z => if ($<= 0 z /\ $<= z 255) then MFinal (FExit z) m
               else raise_v m "~S is not an exit status" a
   | _ => raise_v m "~S is not an exit status" a )
   | _ => MStuck RArgs
End

Definition prim_PSymbolKind_def:
 prim_PSymbolKind m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => ret (VFix ((case a of VSym s => name_kind (text_of_sym s) | _ => 0 )))
   | _ => MStuck RArgs
End

Definition prim_PFilledVector_def:
 prim_PFilledVector m d (args:jitval list) =
   case args of
   [a; x] => (case a of  VFix n => if ($< n 0 \/ $<= 281474976710656 n) then raise_v m "shen-jit.filled-vector: ~S is not a valid length" a else
     let (l, m') = alloc m (OVec (REPLICATE (Num n) x)) in ret_to m' d (VVec l)
   | _ => raise_v m "shen-jit.filled-vector: ~S is not a valid length" a )
   | _ => MStuck RArgs
End

Definition prim_PDictFind_def:
 prim_PDictFind E m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [dv; k] => (case dict_parts m dv of  NONE => raise_v m "~S is not a dictionary" dv
   | SOME (_, _, _, _, bs) =>
     (case prim_nth bs (bucket_index E m k (LENGTH bs)) of  SOME c => (case bucket_find (m.m_heap) k c of  SOME (SOME (kk, vv)) => ret (VPair kk vv)
       | SOME NONE => ret VNil
       | NONE => raise_v m "~S is not a dictionary" dv )
     | NONE => raise_v m "~S is not a dictionary" dv ) )
   | _ => MStuck RArgs
End

Definition prim_PDictPut_def:
 prim_PDictPut E m d (args:jitval list) =
   case args of
   [dv; k; v] => (case dict_parts m dv of  NONE => raise_v m "~S is not a dictionary" dv
   | SOME (l, tag, n, b, bs) =>
     let i = bucket_index E m k (LENGTH bs) in
     let c = (case prim_nth bs i of SOME c => c | NONE => VNil ) in
     (case bucket_find (m.m_heap) k c of  NONE => raise_v m "~S is not a dictionary" dv
     | SOME (SOME _) => ret_to (put_vec m b (replace i (prim_put_in m k v c) bs)) d v
     | SOME NONE =>
       let bs' = replace i (VPair (VPair k v) c) bs in
       let m1 = put_vec m b bs' in
       let n' = (n + 1) in
       if $< (int_of_num (LENGTH bs)) n' then
         (* grow: double, relinking each bucket from its head (dict.c, grow) *)
         let len = (2 * LENGTH bs) in
         let fresh = FOLDL (\acc cell_list. prim_grow E m len cell_list acc) (REPLICATE len VNil) (vec_cells m1 b) in
         let (nb, m2) = alloc m1 (OVec fresh) in
         ret_to (put_vec m2 l [tag; VFix n'; VVec nb]) d v
       else ret_to (put_vec m1 l [tag; VFix n'; VVec b]) d v ) )
   | _ => MStuck RArgs
End

Definition prim_PDictRemove_def:
 prim_PDictRemove E m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [dv; k] => (case dict_parts m dv of  NONE => raise_v m "~S is not a dictionary" dv
   | SOME (l, tag, n, b, bs) =>
     let i = bucket_index E m k (LENGTH bs) in
     let c = (case prim_nth bs i of SOME c => c | NONE => VNil ) in
     (case bucket_find (m.m_heap) k c of  NONE => raise_v m "~S is not a dictionary" dv
     | SOME NONE => ret k
     | SOME (SOME _) => ret_to (put_vec (put_vec m b (replace i (prim_rm m k c) bs)) l [tag; VFix (n - 1); VVec b]) d k ) )
   | _ => MStuck RArgs
End

Definition prim_PDictEntries_def:
 prim_PDictEntries m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [dv] => (case dict_parts m dv of  NONE => raise_v m "~S is not a dictionary" dv
   | SOME (_, _, _, _, bs) =>
     ret (FOLDL (\acc c. prim_walk c acc) VNil bs) )
   | _ => MStuck RArgs
End

Definition prim_PTaggedp_def:
 prim_PTaggedp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a; b] => (case a of  VVec l => (case vec_cells m l of  x :: _ => (case same x b of SOME r => isb r | NONE => MStuck RIdentity )
     | [] => isb F )
   | _ => isb F )
   | _ => MStuck RArgs
End

Definition prim_PSealedp_def:
 prim_PSealedp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a] => (case a of  VSym s => isb ((case tget s (m.m_sealed) of  SOME _ => T
     | NONE => (m.m_seal_user /\ (case tget s (m.m_gfun) of SOME (VClo _) => F | _ => T )) ))
   | _ => isb F )
   | _ => MStuck RArgs
End

Definition prim_PSealing_def:
 prim_PSealing m d (args:jitval list) =
   case args of
   [a] => (case a of  VBool b => ret_to (set_globals m (m.m_gval) (m.m_gfun) (m.m_sealed) b) d a
   | _ => raise_v m "~S is not a boolean" a )
   | _ => MStuck RArgs
End

Definition prim_PInlineBody_def:
 prim_PInlineBody m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VSym s => (case tget s (m.m_gfun) of  SOME (VClo l) => (case tget l (m.m_heap) of  SOME (OClo c _) => ret (code_inline c) | _ => ret VNil )
     | _ => ret VNil )
   | _ => ret VNil )
   | _ => MStuck RArgs
End

Definition prim_PVectorp_def:
 prim_PVectorp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a] => (case a of  VVec l => (case vec_cells m l of  VFix z :: _ => isb ($<= 0 z)
     | VReal r :: _ => isb (ge r 0)
     | _ => isb F )
   | _ => isb F )
   | _ => MStuck RArgs
End

Definition prim_PAbsvector3_def:
 prim_PAbsvector3 m d (args:jitval list) =
   case args of
   [a; b; c] => let (l, m') = alloc m (OVec [a; b; c]) in ret_to m' d (VVec l)
   | _ => MStuck RArgs
End

Definition prim_PQuietp_def:
 prim_PQuietp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [] => isb ((case m.m_handlers of h :: _ => h.h_quiet | [] => F ))
   | _ => MStuck RArgs
End

Definition prim_PIntegerp_def:
 prim_PIntegerp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a] => isb ((case a of  VFix _ => T
   | VReal r => (case to_Z_exact r of SOME _ => T | NONE => F )
   | _ => F ))
   | _ => MStuck RArgs
End

Definition prim_PAppend_def:
 prim_PAppend m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b] => (case vlist a of  SOME l => ret (FOLDR VPair b l)
   | NONE => raise_s m "attempt to append a non-list" )
   | _ => MStuck RArgs
End

Definition prim_PArityp_def:
 prim_PArityp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a; b] => (case (a, b) of ( VSym s, VFix n) => (case tget s (m.m_gfun) of  SOME (VClo l) => (case tget l (m.m_heap) of  SOME (OClo c _) => isb ($= (int_of_num (code_arity c)) n) | _ => isb F )
     | _ => isb F )
   | (_, _) => isb F )
   | _ => MStuck RArgs
End

Definition prim_PInlinedp_def:
 prim_PInlinedp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a; b] => (case a of  VSym s => (case tget s (m.m_gfun) of  SOME (VClo l) => (case tget l (m.m_heap) of  SOME (OClo c _) =>
         (* C compares the list's address. Structural equality here: a redefinition with
            an identical inline body gives the same behavior through either branch. *)
         (case eq_val (m.m_heap) eq_fuel (code_inline c) b of  EqT => isb T | EqF => isb F | EqIdentity => MStuck RIdentity | EqCycle => MStuck RCyclic )
       | _ => isb F )
     | _ => isb F )
   | _ => isb F )
   | _ => MStuck RArgs
End

Definition prim_PBytesNew_def:
 prim_PBytesNew m d (args:jitval list) =
   case args of
   [a] => (case a of  VFix n => if $\/ ($< n 0) ($<= 281474976710656 n) then raise_v m "shen-jit.bytes: ~S is not a valid length" a else
     let (l, m') = alloc m (OBytes (REPLICATE (Num n) 0)) in ret_to m' d (VBytes l)
   | _ => raise_v m "shen-jit.bytes: ~S is not a valid length" a )
   | _ => MStuck RArgs
End

Definition prim_PBytesp_def:
 prim_PBytesp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a] => isb ((case a of VBytes _ => T | _ => F ))
   | _ => MStuck RArgs
End

Definition prim_PBytesLength_def:
 prim_PBytesLength m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VBytes l => ret (VFix (int_of_num (LENGTH (bytes_of m l))))
   | _ => raise_v m "bytes: ~S is not a byte buffer" a )
   | _ => MStuck RArgs
End

Definition prim_PU8_def:
 prim_PU8 m d p (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [b; i] => let w = (case p of PU8 => 1 | PU16 => 2 | _ => 4 ) in
   (case b of  VBytes l => (case i of  VFix z =>
       if $\/ ($< z 0) ($< (int_of_num (LENGTH (bytes_of m l))) (z + int_of_num w))
       then raise_v m "bytes: ~S is not a valid index" i
       else ret (VFix (int_of_num (le_read (TAKE w (DROP (Num z) (bytes_of m l))))))
     | _ => raise_v m "bytes: ~S is not a valid index" i )
   | _ => raise_v m "bytes: ~S is not a byte buffer" b )
   | _ => MStuck RArgs
End

Definition prim_PSetU8_def:
 prim_PSetU8 m d p (args:jitval list) =
   case args of
   [b; i; x] => let w = (case p of PSetU8 => 1 | PSetU16 => 2 | _ => 4 ) in
   (case b of  VBytes l => (case i of  VFix z =>
       if $\/ ($< z 0) ($< (int_of_num (LENGTH (bytes_of m l))) (z + int_of_num w))
       then raise_v m "bytes: ~S is not a valid index" i
       else (case x of  VFix y =>
           if $\/ ($< y 0) ($<= (prim_shl 1 (8 * int_of_num w)) y) then raise_v m "bytes: ~S does not fit" x
           else ret_to (put_bytes m l (splice (Num z) (le_bytes w (Num y)) (bytes_of m l))) d b
         | _ => raise_v m "bytes: ~S does not fit" x )
     | _ => raise_v m "bytes: ~S is not a valid index" i )
   | _ => raise_v m "bytes: ~S is not a byte buffer" b )
   | _ => MStuck RArgs
End

Definition prim_PStringBytes_def:
 prim_PStringBytes m d (args:jitval list) =
   case args of
   [a] => (case a of  VStr s => let (l, m') = alloc m (OBytes (MAP num_of_binary s)) in ret_to m' d (VBytes l)
   | _ => raise_v m "shen-jit.string->bytes: ~S is not a string" a )
   | _ => MStuck RArgs
End

Definition prim_PBytesString_def:
 prim_PBytesString m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b; c] => (case a of  VBytes l => (case (b, c) of ( VFix s, VFix n) =>
       if $\/ ($\/ ($< s 0) ($< n 0)) ($< (int_of_num (LENGTH (bytes_of m l))) (s + n))
       then raise_v m "shen-jit.bytes->string: ~S is not a valid range" b
       else ret (VStr (MAP binary_of_num (TAKE (Num n) (DROP (Num s) (bytes_of m l)))))
     | (_, _) => raise_v m "shen-jit.bytes->string: ~S is not a valid range" b )
   | _ => raise_v m "bytes: ~S is not a byte buffer" a )
   | _ => MStuck RArgs
End

Definition prim_PCopyBytes_def:
 prim_PCopyBytes m d (args:jitval list) =
   case args of
   [a; b; c; e; n] => (case (a, c) of ( VBytes la, VBytes lc) => (case (b, e, n) of ( VFix bi, VFix ei, VFix k) =>
       if $\/ ($\/ ($\/ ($< bi 0) ($< ei 0)) ($< k 0))
              ($\/ ($< (int_of_num (LENGTH (bytes_of m la))) (bi + k)) ($< (int_of_num (LENGTH (bytes_of m lc))) (ei + k)))
       then raise_v m "shen-jit.copy-bytes: ~S is not a valid count" n
       else let src = TAKE (Num k) (DROP (Num ei) (bytes_of m lc)) in
         ret_to (put_bytes m la (splice (Num bi) src (bytes_of m la))) d a
     | (_, _, _) => raise_v m "shen-jit.copy-bytes: ~S is not a valid count" n )
   | (VBytes _, _) => raise_v m "bytes: ~S is not a byte buffer" c
   | (_, _) => raise_v m "bytes: ~S is not a byte buffer" a )
   | _ => MStuck RArgs
End

Definition prim_PBitNot_def:
 prim_PBitNot m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of VFix x => ret (VFix (-x - 1)) | _ => raise_v m "bit operation: ~S is not an integer" a )
   | _ => MStuck RArgs
End

Definition prim_PPopcount_def:
 prim_PPopcount m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of VFix x => ret (VFix (popc 64 (word_of x))) | _ => raise_v m "bit operation: ~S is not an integer" a )
   | _ => MStuck RArgs
End

Definition prim_PClz_def:
 prim_PClz m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VFix x => ret (VFix (if $= x 0 then 62 else clz64 (word_of x)))
   | _ => raise_v m "bit operation: ~S is not an integer" a )
   | _ => MStuck RArgs
End

Definition prim_PCtz_def:
 prim_PCtz m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VFix x => ret (VFix (if $= x 0 then 62 else ctz_go 64 (word_of x) 0 - 2))
   | _ => raise_v m "bit operation: ~S is not an integer" a )
   | _ => MStuck RArgs
End

Definition prim_PBswap32_def:
 prim_PBswap32 m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VFix x => if $\/ ($< x 0) ($<= 4294967296 x) then raise_v m "shen-jit.bswap32: ~S does not fit in 32 bits" a
     else ret (VFix (int_of_num (le_read (REVERSE (le_bytes 4 (Num x))))))
   | _ => raise_v m "bit operation: ~S is not an integer" a )
   | _ => MStuck RArgs
End

Definition prim_PBitAnd_def:
 prim_PBitAnd m d p (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a; b] => (case (a, b) of ( VFix x, VFix y) => (if p = PBitAnd then ret (VFix (int_and x y)) else if p = PBitOr then ret (VFix (int_or x y)) else if p = PBitXor then ret (VFix (int_xor x y))
     else
       if $\/ ($< y 0) ($< 63 y) then raise_v m "bit operation: ~S is not a valid shift" b else
       (if p = PShiftLeft then ret (VFix (of_word (u64 (prim_shl (word_of x) y))))
       else if p = PShiftRight then
         let s = if word_of x >= 9223372036854775808 then (word_of x - 18446744073709551616) else word_of x in
         ret (VFix (of_word (int_and (u64 (prim_shr s y)) 18446744073709551612)))
       else
         if $\/ ($< x 0) ($<= 4294967296 x) then raise_v m "shen-jit.rotate32: ~S does not fit in 32 bits" a else
         let k = int_and y 31 in
         ret (VFix (int_and (int_or (prim_shl x k) (prim_shr x (int_and (32 - k) 31))) 4294967295)) ) )
   | (VFix _, _) => raise_v m "bit operation: ~S is not an integer" b
   | (_, _) => raise_v m "bit operation: ~S is not an integer" a )
   | _ => MStuck RArgs
End

Definition prim_PDecimal_def:
 prim_PDecimal m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [s; e] => (case (s, e) of ( VStr x, VFix ex) =>
     let (mant, own) = prim_split (MAP num_of_binary x) [] in
     ret (VReal (parse_decimal mant (ex + own)))
   | (_, _) => raise_v m "shen-jit.decimal: ~S is not a string and an exponent" s )
   | _ => MStuck RArgs
End

Definition prim_PPvar_def:
 prim_PPvar m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VFix z => if $\/ ($< z 0) ($< 72057594037927935 z) then raise_v m "shen-jit.pvar: ~S is not a valid offset" a
     else ret (VPvar z)
   | _ => raise_v m "shen-jit.pvar: ~S is not a valid offset" a )
   | _ => MStuck RArgs
End

Definition prim_PPvarp_def:
 prim_PPvarp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a] => isb ((case a of VPvar _ => T | _ => F ))
   | _ => MStuck RArgs
End

Definition prim_PPvarOffset_def:
 prim_PPvarOffset m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [a] => (case a of  VPvar z => ret (VFix z) | _ => raise_v m "shen-jit.pvar-offset: ~S is not a Prolog variable" a )
   | _ => MStuck RArgs
End

Definition prim_PDeref_def:
 prim_PDeref m d (args:jitval list) =
   case args of
   [a; b; mark] => prim_deref m d b mark (SUC ((case b of VVec l => LENGTH (vec_cells m l) | _ => 0 ))) a
   | _ => MStuck RArgs
End

Definition prim_PSamep_def:
 prim_PSamep m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [a; b] => (case same a b of SOME r => isb r | NONE => MStuck RIdentity )
   | _ => MStuck RArgs
End

Definition prim_PPointerp_def:
 prim_PPointerp m d (args:jitval list) =
   let isb = boolean m d in
   case args of
   [_] => isb F
   | _ => MStuck RArgs
End

Definition prim_PRaiseCond_def:
 prim_PRaiseCond m d (args:jitval list) =
   case args of
   [] => raise_s m "cond: no clause applies"
   | _ => MStuck RArgs
End

Definition prim_PGetTime_def:
 prim_PGetTime m d (args:jitval list) =
   case args of
   [a] => (case a of  VSym s =>
     if $= s S_run then MIO (JTime T) (\r. (case r of  JTimeIs b => set_stack m (swrite m d (VReal b)) | _ => m ))
     else if $= s S_unix then MIO (JTime F) (\r. (case r of  JTimeIs b => set_stack m (swrite m d (VReal b)) | _ => m ))
     else raise_v m "get-time: ~S is not run or unix" a
   | _ => raise_v m "get-time: ~S is not run or unix" a )
   | _ => MStuck RArgs
End

Definition prim_POpen_def:
 prim_POpen m d (args:jitval list) =
   case args of
   [path; dir] => (case path of  VStr ps =>
     let home = (case tget S__home_directory_ (m.m_gval) of SOME (VStr h) => h | _ => [] ) in
     let go = \ds. MIO (JOpen (home ++ ps) ds) (\r. (case r of  JOpened h => let (l, m') = alloc m (OStream h ds T) in set_stack m' (swrite m' d (VStream l))
       | _ => (case raise_v m "open: cannot open ~S" path of MTau m' => m' | _ => m ) )) in
     (case dir of  VSym s =>
       if $= s S_out then go SOut
       else if $= s S_in then go SIn
       else raise_v m "open: the direction ~S is not in or out" dir
     | _ => raise_v m "open: the direction ~S is not in or out" dir )
   | _ => raise_v m "open: ~S is not a string" path )
   | _ => MStuck RArgs
End

Definition prim_PClose_def:
 prim_PClose m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [s] => (case s of  VStream l => (case tget l (m.m_heap) of  SOME (OStream h dr T) =>
       (* The stream is closed either way; a failed flush or fclose raises (prims.c, 0.4). *)
       let m1 = set_heap m (tset l (OStream h dr F) (m.m_heap)) in
       MIO (JClose h) (\r. (case r of  JFailed => (case raise_s m1 "close: the write failed" of MTau m' => m' | _ => m1 )
         | _ => set_stack m1 (swrite m1 d VNil) ))
     | _ => ret VNil )
   | _ => raise_v m "close: ~S is not a stream" s )
   | _ => MStuck RArgs
End

Definition prim_PReadByte_def:
 prim_PReadByte m d (args:jitval list) =
   case args of
   [s] => (case s of  VStream l => (case tget l (m.m_heap) of  SOME (OStream h SIn T) => MIO (JRead h) (\r. (case r of  JByte b => set_stack m (swrite m d (VFix (int_of_num b)))
       (* 0.6: a read error raises (prims.c read_byte); the binary appends strerror. *)
       | JReadFailed => (case raise_s m "read-byte: the read failed" of MTau m' => m' | _ => m )
       | _ => set_stack m (swrite m d (VFix (-1:int))) ))
     | _ => raise_v m "read-byte: ~S is not an open input stream" s )
   | _ => raise_v m "read-byte: ~S is not an open input stream" s )
   | _ => MStuck RArgs
End

Definition prim_PWriteByte_def:
 prim_PWriteByte m d (args:jitval list) =
   case args of
   [b; s] => (case s of  VStream l => (case tget l (m.m_heap) of  SOME (OStream h SOut T) => (case b of  VFix z =>
         if ($<= 0 z /\ $<= z 255)
         (* fputc returning EOF raises (prims.c, 0.4); buffering decides when the environment says so. *)
         then MIO (JWrite h (Num z)) (\r. (case r of  JFailed => (case raise_s m "write-byte: the write failed" of MTau m' => m' | _ => m )
           | _ => set_stack m (swrite m d b) ))
         else raise_v m "write-byte: ~S is not a byte" b
       | _ => raise_v m "write-byte: ~S is not a byte" b )
     | _ => raise_v m "write-byte: ~S is not an open output stream" s )
   | _ => raise_v m "write-byte: ~S is not an open output stream" s )
   | _ => MStuck RArgs
End

Definition prim_PReadFile_def:
 prim_PReadFile m d (args:jitval list) =
   case args of
   [path; as_list] => (case path of  VStr ps =>
     let home = (case tget S__home_directory_ (m.m_gval) of SOME (VStr h) => h | _ => [] ) in
     MIO (JReadFile (home ++ ps)) (\r. (case r of  JFile bs =>
         set_stack m (swrite m d ((case as_list of  VBool T => of_list (MAP (\b. VFix (int_of_num b)) bs)
           | _ => VStr (MAP binary_of_num bs) )))
       (* 0.6: a read error after the open raises, with no partial data (prims.c read_file). *)
       | JReadFailed => (case raise_s m "read-file: the read failed" of MTau m' => m' | _ => m )
       | _ => (case raise_v m "open: cannot open ~S" path of MTau m' => m' | _ => m ) ))
   | _ => raise_v m "open: ~S is not a string" path )
   | _ => MStuck RArgs
End

Definition prim_PWriteBytes_def:
 prim_PWriteBytes m d (args:jitval list) =
   let ret = ret_to m d in
   case args of
   [b; i; n; s] => (* 0.6, prims.c write_bytes: the buffer, then the range, then the stream, then one fwrite,
      which N = 0 skips. It returns N. *)
   (case b of  VBytes l => (case (i, n) of ( VFix iz, VFix nz) =>
       if $\/ ($\/ ($< iz 0) ($< nz 0)) ($< (int_of_num (LENGTH (bytes_of m l))) (iz + nz))
       then raise_v m "shen-jit.write-bytes: ~S is not a valid range" i
       else (case s of  VStream ls => (case tget ls (m.m_heap) of  SOME (OStream h SOut T) =>
             if $= nz 0 then ret n
             else MIO (JWrites h (TAKE (Num nz) (DROP (Num iz) (bytes_of m l)))) (\r. (case r of  JFailed => (case raise_s m "shen-jit.write-bytes: the write failed" of MTau m' => m' | _ => m )
               | _ => set_stack m (swrite m d n) ))
           | _ => raise_v m "shen-jit.write-bytes: ~S is not an open output stream" s )
         | _ => raise_v m "shen-jit.write-bytes: ~S is not an open output stream" s )
     | (_, _) => raise_v m "shen-jit.write-bytes: ~S is not a valid range" i )
   | _ => raise_v m "bytes: ~S is not a byte buffer" b )
   | _ => MStuck RArgs
End

Definition prim_step_def:
 prim_step E ptab m d p args =
   case p of
     PAdd => prim_PAdd m d p args
   | PSub => prim_PAdd m d p args
   | PMul => prim_PAdd m d p args
   | PDiv => prim_PAdd m d p args
   | PLt => prim_PLt m d p args
   | PGt => prim_PLt m d p args
   | PLe => prim_PLt m d p args
   | PGe => prim_PLt m d p args
   | PEq => prim_PEq m d args
   | PNumberp => prim_PNumberp m d args
   | PCollect => prim_PCollect m d args
   | PCons => prim_PCons m d args
   | PHd => prim_PHd m d args
   | PTl => prim_PTl m d args
   | PConsp => prim_PConsp m d args
   | PStringp => prim_PStringp m d args
   | PAbsvector => prim_PAbsvector m d args
   | PAbsvectorp => prim_PAbsvectorp m d args
   | PGetAddress => prim_PGetAddress m d args
   | PSetAddress => prim_PSetAddress m d args
   | PSet => prim_PSet m d args
   | PValue => prim_PValue m d args
   | PSimpleError => prim_PSimpleError m d args
   | PErrorToString => prim_PErrorToString m d args
   | PCn => prim_PCn m d args
   | PPos => prim_PPos m d args
   | PTlstr => prim_PTlstr m d args
   | PStr => prim_PStr m d args
   | PNString => prim_PNString m d args
   | PStringN => prim_PStringN m d args
   | PIntern => prim_PIntern m d args
   | PEvalKl => prim_PEvalKl m d args
   | PCharStreamp => prim_PCharStreamp m d args
   | PReadUnitString => prim_PReadUnitString m d args
   | PWriteString => prim_PWriteString m d args
   | PInstall => prim_PInstall ptab m d args
   | PSymbolp => prim_PSymbolp m d args
   | PHash => prim_PHash E m d args
   | PExit => prim_PExit m d args
   | PSymbolKind => prim_PSymbolKind m d args
   | PFilledVector => prim_PFilledVector m d args
   | PDictFind => prim_PDictFind E m d args
   | PDictPut => prim_PDictPut E m d args
   | PDictRemove => prim_PDictRemove E m d args
   | PDictEntries => prim_PDictEntries m d args
   | PTaggedp => prim_PTaggedp m d args
   | PSealedp => prim_PSealedp m d args
   | PSealing => prim_PSealing m d args
   | PInlineBody => prim_PInlineBody m d args
   | PVectorp => prim_PVectorp m d args
   | PAbsvector3 => prim_PAbsvector3 m d args
   | PQuietp => prim_PQuietp m d args
   | PIntegerp => prim_PIntegerp m d args
   | PAppend => prim_PAppend m d args
   | PArityp => prim_PArityp m d args
   | PInlinedp => prim_PInlinedp m d args
   | PBytesNew => prim_PBytesNew m d args
   | PBytesp => prim_PBytesp m d args
   | PBytesLength => prim_PBytesLength m d args
   | PU8 => prim_PU8 m d p args
   | PU16 => prim_PU8 m d p args
   | PU32 => prim_PU8 m d p args
   | PSetU8 => prim_PSetU8 m d p args
   | PSetU16 => prim_PSetU8 m d p args
   | PSetU32 => prim_PSetU8 m d p args
   | PStringBytes => prim_PStringBytes m d args
   | PBytesString => prim_PBytesString m d args
   | PCopyBytes => prim_PCopyBytes m d args
   | PBitNot => prim_PBitNot m d args
   | PPopcount => prim_PPopcount m d args
   | PClz => prim_PClz m d args
   | PCtz => prim_PCtz m d args
   | PBswap32 => prim_PBswap32 m d args
   | PBitAnd => prim_PBitAnd m d p args
   | PBitOr => prim_PBitAnd m d p args
   | PBitXor => prim_PBitAnd m d p args
   | PShiftLeft => prim_PBitAnd m d p args
   | PShiftRight => prim_PBitAnd m d p args
   | PRotate32 => prim_PBitAnd m d p args
   | PDecimal => prim_PDecimal m d args
   | PPvar => prim_PPvar m d args
   | PPvarp => prim_PPvarp m d args
   | PPvarOffset => prim_PPvarOffset m d args
   | PDeref => prim_PDeref m d args
   | PSamep => prim_PSamep m d args
   | PPointerp => prim_PPointerp m d args
   | PRaiseCond => prim_PRaiseCond m d args
   | PGetTime => prim_PGetTime m d args
   | POpen => prim_POpen m d args
   | PClose => prim_PClose m d args
   | PReadByte => prim_PReadByte m d args
   | PWriteByte => prim_PWriteByte m d args
   | PReadFile => prim_PReadFile m d args
   | PWriteBytes => prim_PWriteBytes m d args
   | q => if is_excluded q then MStuck (RExcluded q) else MStuck RArgs
End

val _ = export_theory();
