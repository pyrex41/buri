open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     int_bitwiseTheory comparisonTheory stringTheory optionTheory
     buriJitFloatTheory buriJitMachineTheory buriJitEqualityTheory buriJitMemoryTheory
     buriObservationTheory buriKLSyntaxTheory buriKLValueTheory buriKLParseTheory
     buriKLPrimitivesTheory buriKLControlTheory buriKLPortTheory;
val _ = new_theory "buriJitProfile";
Definition double_of_def:
 double_of n = ((case n of
 | NInt z => buriJitFloat$of_Z z | NFloat b => b))
End
Definition jit_inexact_op_def:
 jit_inexact_op (p:buriKLSyntax$prim) a b = (let x = double_of a in let y = double_of b in
 (case p of
 | PAdd => SOME (NFloat (buriJitFloat$add x y))
 | PSub => SOME (NFloat (buriJitFloat$sub x y))
 | PMul => SOME (NFloat (buriJitFloat$mul x y))
 | PDiv => if buriJitFloat$is_zero y then NONE else SOME (NFloat (buriJitFloat$div x y))
 | _ => NONE))
End
Definition jit_order_def:
 jit_order (p:buriKLSyntax$prim) cmp = (case p of
   PGt => cmp = SOME GREATER | PLt => cmp = SOME LESS | PEqual => cmp = SOME EQUAL
 | PGe => cmp = SOME GREATER \/ cmp = SOME EQUAL
 | PLe => cmp = SOME LESS \/ cmp = SOME EQUAL | _ => F)
End
Definition flip_def:
 flip cmp = (case cmp of SOME LESS => SOME GREATER | SOME GREATER => SOME LESS | _ => cmp)
End
Definition jit_inexact_cmp_def:
 jit_inexact_cmp p a b = (case (a,b) of
   (NInt x,NFloat y) => jit_order p (compare_fix_real x y)
 | (NFloat x,NInt y) => jit_order p (flip (compare_fix_real y x))
 | _ => jit_order p (buriJitFloat$compare (double_of a) (double_of b)))
End
Definition jit_int_div_def:
 jit_int_div x y = (NFloat (buriJitFloat$div (buriJitFloat$of_Z x) (buriJitFloat$of_Z y)))
End
Definition jit_str_other_def:
 jit_str_other (v:buriKLValue$value) = ((case v of
 | VStr s => SOME ([34] ++ s ++ [34])
 | VNil => SOME (of_string "()")
 | VCons _ _ => SOME (of_string "#<pair>")
 | VVec _ => SOME (of_string "#<absvector>")
 | VStream _ => SOME (of_string "#<stream>")
 | VExn _ => SOME (of_string "#<exception>")
 | VLam _ _ _ => SOME (of_string "#<procedure>")
 | VFrozen _ _ => SOME (of_string "#<procedure>")
 | VPartial _ _ => SOME (of_string "#<procedure>")
 | _ => NONE))
End
Definition jit_sys_message_def:
 jit_sys_message x = ((case x of
 | XDivZero => of_string "division by zero"
 | XCondFail => of_string "cond: no clause applies"
 | _ => of_string "error"))
End
Definition jit_time_def:
 jit_time (nm:num list) z = (if (0 <= z /\ z < 18446744073709551616) then SOME (NFloat (Num z)) else NONE)
End
Definition jit_profile_def:
 jit_profile = (<| inexact_op := jit_inexact_op; inexact_cmp := jit_inexact_cmp;
   int_div_inexact := jit_int_div; float_text := format_real; str_other := jit_str_other;
   sys_message := jit_sys_message; absvector_fill := VSym (of_string "shen.fail!");
   time_value := jit_time; stack_limit := NONE; heap_limit := NONE |>)
End
Definition jit_char_text_def:
 jit_char_text z = (utf8_of z)
End
Definition is_fixed_name_def:
 is_fixed_name f = (EXISTS (\(nm,opid,ar). text_eqb f (of_string nm)) buriJitMachine$prim_table \/
 keyword f \/ text_eqb f (of_string "do") \/ text_eqb f (of_string "thaw") \/
 text_eqb f (of_string "protect"))
End
val _ = type_abbrev ("pp_rule", ``:profile -> buriKLValue$value list -> store -> presult``);
Definition pp_raise_def:
 pp_raise msg = (throw (XUser (of_string msg)))
End
Definition pp_bool_def:
 pp_bool b s = (ret (VBool b) s)
End
Definition id_eq_rules_def:
 id_eq_rules = (<| int_range := NONE; char_text := (\z. NONE); object_identity := T;
 arity_errors := F; defun_allowed := (\s f. T); time_kind_ok := (\k. T);
 unchecked_writes := F; resource_exn := (\r. NONE); port_prim := (\g. NONE) |>)
End
Definition pp_eq_def:
 pp_eq P s a b = (kl_eq_r id_eq_rules P s.heap a b)
End
Definition pp_same_def:
 pp_same a b = (case (a,b) of
   (VNum (NInt x), VNum (NInt y)) => SOME (x = y)
 |    (VNum (NFloat _), VNum (NFloat _)) => NONE
 |    (VSym x, VSym y) => SOME (x = y)
 |    (VBool x, VBool y) => SOME (x = y)
 |    (VNil, VNil) => SOME T
 |    (VVec x, VVec y) => SOME (x = y)
 |    (VStream x, VStream y) => SOME (x = y)
 | (VCons _ _,VCons _ _) => NONE
 | (VStr _,VStr _) => NONE
 | (VExn _,VExn _) => NONE
 | (VPartial _ _,VPartial _ _) => NONE
 | (VLam _ _ _,VLam _ _ _) => opaque_eq a b
 | (VLam _ _ _,VFrozen _ _) => opaque_eq a b
 | (VFrozen _ _,VLam _ _ _) => opaque_eq a b
 | (VFrozen _ _,VFrozen _ _) => opaque_eq a b
 | _ => SOME F)
End
Definition pp_identity_def:
 pp_identity r s = ((case r of
 | SOME b => pp_bool b s | NONE => PDone (OWrong (of_string "identity-undefined"))))
End
Definition kl_list_def:
 kl_list v = (case v of VNil => SOME [] | VCons a d => OPTION_MAP (CONS a) (kl_list d) | _ => NONE)
End
Definition cells_def:
 cells s l = (if l < LENGTH s.heap then EL l s.heap else [])
End
Definition alloc_vec_def:
 alloc_vec P xs s = (if alloc_ok P s.heap (LENGTH xs) then
 ret (VVec (LENGTH s.heap)) (s with heap := s.heap ++ [xs]) else PDone (OFail RHeap))
End
Definition put_cells_def:
 put_cells s l xs = (s with heap := replace_nth l xs s.heap)
End
Definition pp_symbolp_def:
 pp_symbolp (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [VSym _] => pp_bool T s | _ => pp_bool F s))
End
Definition pp_integerp_def:
 pp_integerp (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [VNum (NInt _)] => pp_bool T s
 | [VNum (NFloat r)] => pp_bool ((case buriJitFloat$to_Z_exact r of SOME _ => T | NONE => F)) s
 | _ => pp_bool F s))
End
Definition pp_append_def:
 pp_append (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [a; b] => (case kl_list a of
   | SOME l => ret (FOLDR VCons b l) s | NONE => pp_raise "attempt to append a non-list")
 | _ => pp_raise "attempt to append a non-list"))
End
Definition pp_absvector3_def:
 pp_absvector3 (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [a; b; c] => alloc_vec P [a; b; c] s | _ => pp_raise "shen-jit.absvector3"))
End
Definition pp_filled_vector_def:
 pp_filled_vector (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [VNum (NInt n); x] =>
   if (n < 0 \/ 281474976710656 <= n) then pp_raise "shen-jit.filled-vector: not a valid length"
   else alloc_vec P (REPLICATE (Num n) x) s
 | _ => pp_raise "shen-jit.filled-vector: not a valid length"))
End
Definition pp_taggedp_def:
 pp_taggedp (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [VVec l; b] => (case cells s l of x :: _ => pp_identity (pp_same x b) s | [] => pp_bool F s)
 | _ => pp_bool F s))
End
Definition pp_vectorp_def:
 pp_vectorp (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [VVec l] => (case cells s l of
   | VNum (NInt z) :: _ => pp_bool (0 <= z) s
   | VNum (NFloat r) :: _ => pp_bool (buriJitFloat$ge r 0) s
   | _ => pp_bool F s)
 | _ => pp_bool F s))
End
Definition pp_symbol_kind_def:
 pp_symbol_kind (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [VSym x] => ret (VNum (NInt (name_kind (MAP binary_of_num x)))) s
 | _ => ret (VNum (NInt 0)) s))
End
Definition pp_samep_def:
 pp_samep (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [a; b] => pp_identity (pp_same a b) s | _ => pp_raise "shen-jit.same?"))
End
Definition pp_char_streamp_def:
 pp_char_streamp (P:profile) (args:buriKLValue$value list) (s:store) = (pp_bool F s)
End
Definition pp_no_char_streams_def:
 pp_no_char_streams (P:profile) (args:buriKLValue$value list) (s:store) = (pp_raise "character streams are not supported")
End
Definition pp_hash_def:
 pp_hash hash (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [a; VNum (NInt n)] =>
   if n <= 0 then pp_raise "hash: not a valid bound"
   else let h = hash s.heap a - zquot (hash s.heap a) n * n in ret (VNum (NInt (if h = 0 then 1 else h))) s
 | _ => pp_raise "hash: not a valid bound"))
End
Definition decimal_split_aux_def:
 decimal_split_aux xs acc = (case xs of
   [] => (REVERSE acc,0:int)
 | 101::r =>
   let (neg,ds) = case r of 45::q => (T,q) | 43::q => (F,q) | _ => (F,r) in
   let (v,count,rest) = scan_digits ds 0 0 in (REVERSE acc,if neg then -v else v)
 | c::r => decimal_split_aux r (c::acc))
End
Definition decimal_split_def:
 decimal_split x = (decimal_split_aux x [])
End
Definition pp_decimal_def:
 pp_decimal (P:profile) (args:buriKLValue$value list) (s:store) = ((case args of
 | [VStr x; VNum (NInt ex)] => let (mant, own) = decimal_split x in
   ret (VNum (NFloat (buriJitFloat$parse_decimal mant (ex + own)))) s
 | _ => pp_raise "shen-jit.decimal: not a string and an exponent"))
End
Definition dict_parts_def:
 dict_parts s (d:buriKLValue$value) = (case d of
   VVec l => (case cells s l of
     [tag;VNum (NInt n);VVec b] =>
       if n < 0 then NONE else
       let bs = cells s b in
       let len = int_of_num (LENGTH bs) in
       if 0 < len /\ int_and len (len - 1) = 0 then SOME (l,tag,n,b,bs) else NONE
   | _ => NONE)
 | _ => NONE)
End
Definition bucket_index_def:
 bucket_index hash s (k:buriKLValue$value) len = (to_nat (int_and (hash s.heap k) (int_of_num len - 1)))
End
Definition bucket_find_def:
 bucket_find eq k (c:buriKLValue$value) = (case c of
   VNil => SOME NONE
 | VCons (VCons kk vv) r => (case eq kk k of
     SOME T => SOME (SOME (kk,vv)) | SOME F => bucket_find eq k r | NONE => NONE)
 | _ => NONE)
End
Definition not_dict_def:
 not_dict = (pp_raise "not a dictionary")
End
Definition pp_dict_find_def:
 pp_dict_find hash (P:profile) args s = (case args of
   [dv;k] => (case dict_parts s dv of
      NONE => not_dict
    | SOME (_,_,_,_,bs) =>
      let i = bucket_index hash s k (LENGTH bs) in
      if i < LENGTH bs then
        (case bucket_find (pp_eq P s) k (EL i bs) of
           SOME (SOME (kk,vv)) => ret (VCons kk vv) s
         | SOME NONE => ret VNil s | NONE => not_dict)
      else not_dict)
 | _ => not_dict)
End
Definition dict_put_in_def:
 dict_put_in eq (k:buriKLValue$value) v (c:buriKLValue$value) = (case c of
   VCons (VCons kk vv) r => (case eq kk k of
     SOME T => VCons (VCons kk v) r
   | _ => VCons (VCons kk vv) (dict_put_in eq k v r))
 | _ => c)
End
Definition dict_rm_def:
 dict_rm eq (k:buriKLValue$value) (c:buriKLValue$value) = (case c of
   VCons (VCons kk vv) r => (case eq kk k of
     SOME T => r
   | _ => VCons (VCons kk vv) (dict_rm eq k r))
 | _ => c)
End
Definition dict_rehash_def:
 dict_rehash hash s len acc (cl:buriKLValue$value) = (case cl of
   VCons (VCons kk vv) r =>
     let j = bucket_index hash s kk len in
     let old = if j < LENGTH acc then EL j acc else VNil in
     dict_rehash hash s len (replace_nth j (VCons (VCons kk vv) old) acc) r
 | _ => acc)
End
Definition pp_dict_put_def:
 pp_dict_put hash P args s = (case args of
   [dv;k;v] => (case dict_parts s dv of
      NONE => not_dict
    | SOME (l,tag,n,b,bs) =>
      let eq = pp_eq P s in
      let i = bucket_index hash s k (LENGTH bs) in
      let c = if i < LENGTH bs then EL i bs else VNil in
      (case bucket_find eq k c of
         NONE => not_dict
       | SOME (SOME _) => ret v (put_cells s b (replace_nth i (dict_put_in eq k v c) bs))
       | SOME NONE =>
         let s1 = put_cells s b (replace_nth i (VCons (VCons k v) c) bs) in
         let n' = n + 1 in
         if int_of_num (LENGTH bs) < n' then
           let len = 2 * LENGTH bs in
           let fresh = FOLDL (dict_rehash hash s len) (REPLICATE len VNil) (cells s1 b) in
           if alloc_ok P s1.heap len then
             let nb = LENGTH s1.heap in
             let s2 = s1 with heap := s1.heap ++ [fresh] in
             ret v (put_cells s2 l [tag;VNum (NInt n');VVec nb])
           else PDone (OFail RHeap)
         else ret v (put_cells s1 l [tag;VNum (NInt n');VVec b])))
 | _ => not_dict)
End
Definition pp_dict_remove_def:
 pp_dict_remove hash P args s = (case args of
   [dv;k] => (case dict_parts s dv of
      NONE => not_dict
    | SOME (l,tag,n,b,bs) =>
      let eq = pp_eq P s in
      let i = bucket_index hash s k (LENGTH bs) in
      let c = if i < LENGTH bs then EL i bs else VNil in
      (case bucket_find eq k c of
         NONE => not_dict
       | SOME NONE => ret k s
       | SOME (SOME _) =>
         ret k (put_cells (put_cells s b (replace_nth i (dict_rm eq k c) bs))
                  l [tag;VNum (NInt (n - 1));VVec b])))
 | _ => not_dict)
End
Definition dict_walk_def:
 dict_walk acc (c:buriKLValue$value) = (case c of VCons (VCons kk vv) r => dict_walk (VCons (VCons kk vv) acc) r | _ => acc)
End
Definition pp_dict_entries_def:
 pp_dict_entries (P:profile) args s = (case args of
   [dv] => (case dict_parts s dv of
      NONE => not_dict
    | SOME (_,_,_,_,bs) => ret (FOLDL dict_walk VNil bs) s)
 | _ => not_dict)
End
Definition jit_port_prim_core_table_def:
 jit_port_prim_core_table : (string # num # pp_rule) list = ([("shen-jit.symbol?", 1, pp_symbolp); ("shen-jit.integer?", 1, pp_integerp);
  ("shen-jit.append", 2, pp_append); ("shen-jit.absvector3", 3, pp_absvector3);
  ("shen-jit.filled-vector", 2, pp_filled_vector); ("shen-jit.tagged?", 2, pp_taggedp);
  ("shen-jit.vector?", 1, pp_vectorp); ("shen-jit.symbol-kind", 1, pp_symbol_kind);
  ("shen-jit.same?", 2, pp_samep); ("char-stream?", 1, pp_char_streamp);
  ("read-unit-string", 1, pp_no_char_streams); ("write-string", 2, pp_no_char_streams);
  ("shen-jit.decimal", 2, pp_decimal); ("shen-jit.dict-entries", 1, pp_dict_entries)])
End
Definition jit_port_prim_hash_table_def:
 jit_port_prim_hash_table hash : (string # num # pp_rule) list = ([("shen-jit.hash", 2, pp_hash hash);
  ("shen-jit.dict-find", 2, pp_dict_find hash); ("shen-jit.dict-put", 3, pp_dict_put hash);
  ("shen-jit.dict-remove", 2, pp_dict_remove hash)])
End
Definition jit_port_prim_table_def:
 jit_port_prim_table hash = (jit_port_prim_core_table ++ jit_port_prim_hash_table hash)
End
Definition pp_lookup_def:
 pp_lookup (tbl:(string # num # pp_rule) list) f = (case FIND (\(nm,n,r). text_eqb f (of_string nm)) tbl of
   SOME (_,n,r) => SOME (n,r) | NONE => NONE)
End
Definition jit_port_prims_proposed_def:
 jit_port_prims_proposed hash = (pp_lookup (jit_port_prim_table hash))
End
Definition jit_port_prims_core_def:
 jit_port_prims_core = (pp_lookup jit_port_prim_core_table)
End
Definition jit_port_prims_residual_def:
 jit_port_prims_residual = ([("shen-jit.write-bytes", "byte buffers: KL has no value for one (a vector fails absvector?, a string string?)");
  ("shen-jit.string->bytes", "byte buffers"); ("shen-jit.bytes-length", "byte buffers"); ("shen-jit.u8", "byte buffers");
  ("shen-jit.pvar", "Prolog variables: KL has no value for one"); ("shen-jit.pvar?", "Prolog variables");
  ("shen-jit.pvar-offset", "Prolog variables"); ("shen-jit.deref", "Prolog variables");
  ("shen-jit.read-file", "one request for a whole file: KL's requests are open, read and close");
  ("shen-jit.exit", "an exit status: KL has no such outcome");
  ("shen-jit.quiet?", "reads the bytecode's handler stack"); ("shen-jit.mark-toplevel", "excluded in JitBytecode (is_excluded)");
  ("shen-jit.trace-text", "excluded in JitBytecode (is_excluded)");
  ("shen-jit.install", "reads and makes code objects"); ("shen-jit.inline-body", "reads a code object");
  ("shen-jit.sealed?", "reads the image's sealed set (OB-JIT-IMAGE)"); ("shen-jit.sealing", "sets the image's sealing flag");
  ("shen-jit.inlined?", "reads a code object (0 uses at v0.6: stage 0 seals every input)");
  ("shen-jit.arity?", "reads a code object (0 uses at v0.6)")])
End
Definition port_prims_census_def:
 port_prims_census = (["char-stream?"; "read-unit-string"; "shen-jit.absvector3"; "shen-jit.append"; "shen-jit.bytes-length";
  "shen-jit.decimal"; "shen-jit.deref"; "shen-jit.dict-entries"; "shen-jit.dict-find"; "shen-jit.dict-put";
  "shen-jit.dict-remove"; "shen-jit.exit"; "shen-jit.filled-vector"; "shen-jit.hash"; "shen-jit.inline-body";
  "shen-jit.install"; "shen-jit.integer?"; "shen-jit.mark-toplevel"; "shen-jit.pvar"; "shen-jit.pvar-offset";
  "shen-jit.pvar?"; "shen-jit.quiet?"; "shen-jit.read-file"; "shen-jit.same?"; "shen-jit.sealed?";
  "shen-jit.sealing"; "shen-jit.string->bytes"; "shen-jit.symbol-kind"; "shen-jit.symbol?"; "shen-jit.tagged?";
  "shen-jit.trace-text"; "shen-jit.u8"; "shen-jit.vector?"; "shen-jit.write-bytes"; "write-string"])
End
Definition jit_rules_def:
 jit_rules sealed = (<| int_range := SOME (fix_min,fix_max);
 char_text := jit_char_text; object_identity := T; arity_errors := T;
 defun_allowed := (\s f. ~(is_fixed_name f \/ EXISTS (text_eqb f) sealed));
 time_kind_ok := (\k. text_eqb k (of_string "run") \/ text_eqb k (of_string "unix"));
 unchecked_writes := F;
 resource_exn := (\r. case r of
   RHeap => SOME (XUser (of_string "out of memory"))
 | RStack => SOME (XUser (of_string "stack overflow")));
 port_prim := (\g. NONE) |>)
End
Definition fix_max_val_def:
 fix_max_val = (fix_max)
End
Definition pcall_def:
 pcall hash nm P args s = ((case jit_port_prims_proposed hash (of_string nm) of SOME (_, r) => SOME (r P args s) | NONE => NONE))
End
Definition sym_def:
 sym x = (VSym (of_string x))
End
Definition hash0_def:
 hash0 (h:buriKLValue$value list list) (v:buriKLValue$value) = (0:int)
End
Definition s_tag_def:
 s_tag = (<| heap := [[sym "tuple"; VNil]; [VNum (NInt 3)]; [VCons VNil VNil]]; gvals := []; gfuns := [] |>)
End
Definition d0_def:
 d0 = (<| heap := [[sym "dict"; VNum (NInt 0); VVec 1]; [VNil]]; gvals := []; gfuns := [] |>)
End
Definition d1_def:
 d1 = (<| heap := [[sym "dict"; VNum (NInt 1); VVec 1]; [VCons (VCons (sym "a") (VNum (NInt 1))) VNil]]; gvals := []; gfuns := [] |>)
End
Definition d1'_def:
 d1' = (<| heap := [[sym "dict"; VNum (NInt 1); VVec 1]; [VCons (VCons (sym "a") (VNum (NInt 9))) VNil]]; gvals := []; gfuns := [] |>)
End
Definition d2_def:
 d2 = (<| heap := [[sym "dict"; VNum (NInt 2); VVec 2];
  [VCons (VCons (sym "b") (VNum (NInt 2))) (VCons (VCons (sym "a") (VNum (NInt 1))) VNil)];
  [VCons (VCons (sym "a") (VNum (NInt 1))) (VCons (VCons (sym "b") (VNum (NInt 2))) VNil); VNil]]; gvals := []; gfuns := [] |>)
End
Definition d1_removed_def:
 d1_removed = (<| heap := [[sym "dict"; VNum (NInt 0); VVec 1]; [VNil]]; gvals := []; gfuns := [] |>)
End
Datatype:
 disposition = In_profile | In_port_rules | In_bytecode | Partly_stated | Ledger_only
End
Datatype:
 deviation = <| d_id : string; d_rule : string; d_where : disposition; d_ledger : string |>
End
Definition Dev_def:
 Dev ident rule place ledger = (<| d_id := ident; d_rule := rule; d_where := place; d_ledger := ledger |>)
End
Definition deviations_def:
 deviations = ([Dev "fixnum-overflow" "integers are 62-bit; a result out of range raises integer overflow (semantics.md s3)"
    In_port_rules "OB-JIT-DEV-FIXNUM";
  Dev "ieee-doubles" "reals are binary64; mixed arithmetic gives a real" In_profile "OB-JIT-FLOAT-MODEL";
  Dev "division" "integer division exact or real; any zero divisor raises" In_profile "OB-JIT-DEV-DIVISION";
  Dev "mixed-equality" "= and comparisons across integers and reals are exact (s3); #2 fixed at this pin" In_profile "OB-JIT-ISSUE-2";
  Dev "nan-identity" "a NaN is = to itself as one object and to nothing else" In_bytecode "OB-JIT-NAN-IDENTITY";
  Dev "literals" "reader overrides make out-of-range literals reals (s3)" Ledger_only "OB-JIT-DEV-LITERALS";
  Dev "printing" "reals print shortest round-trip digits (s3)" In_profile "OB-JIT-DEV-PRINTING";
  Dev "byte-strings" "strings are bytes; n->string makes one byte of 0 to 255 and UTF-8 of other scalar values (s4, 0.6)" In_port_rules "OB-JIT-DEV-BYTES";
  Dev "hash" "hash is consistent with = and hashes 8 and 8.0 alike (s6)" In_bytecode "OB-JIT-DEV-HASH";
  Dev "closure-equality" "closures and streams compare by identity; two exceptions stay undefined here (s6)" Partly_stated "OB-JIT-DEV-IDENTITY";
  Dev "error-to-string" "error-to-string of a non-exception raises (s8)" In_bytecode "OB-JIT-DEV-ETS";
  Dev "cond-no-clause" "cond with no true clause raises (s9)" In_profile "OB-JIT-DEV-COND";
  Dev "no-partial" "a named call of the wrong arity raises; there is no partial application (s9)"
    In_port_rules "OB-JIT-DEV-ARITY";
  Dev "symbols-not-procedures" "applying a symbol raises (s9)" In_bytecode "OB-JIT-DEV-APPLY";
  Dev "defun-validation" "malformed defun raises at definition (s10)" Ledger_only "OB-JIT-DEV-DEFUN";
  Dev "fixed-names" "defun of a fixed name raises (s10)" In_port_rules "OB-JIT-DEV-SEALING";
  Dev "sealing" "defun of a sealed name raises; sealed calls bind once (s10)" In_port_rules "OB-JIT-DEV-SEALING";
  Dev "lazy-lambda-form" "lambda forms are made on first fn; a placeholder before that (s11)" Ledger_only "OB-JIT-DEV-LAZY-FORM";
  Dev "get-time" "get-time takes run and unix only, and returns reals (s12)" In_port_rules "OB-JIT-DEV-TIME";
  Dev "char-streams" "char-stream? is false; read-unit-string and write-string raise (s12)" In_bytecode "OB-JIT-DEV-CHAR";
  Dev "catchable-resources" "stack overflow and out of memory are catchable errors (s14)"
    In_port_rules "OB-JIT-DEV-RESOURCES";
  Dev "cyclic-equality" "= on a cycle, or past its budgets, ends the process; #3's deep-term crash is fixed (s6)" Ledger_only "OB-JIT-ISSUE-3"])
End
val goals = [
 ("jit_division_by_zero_real", ``!a b.
 buriJitFloat$is_zero (double_of b) = T ==> jit_inexact_op PDiv a b = NONE``),
 ("jit_absvector_fill", ``jit_profile.absvector_fill = VSym (of_string "shen.fail!")``),
 ("jit_overflow_raises", ``!sealed s.
 rule_arith_r (jit_rules sealed) jit_profile PAdd ($+) [VNum (NInt fix_max_val); VNum (NInt 1)] s = dom PAdd``),
 ("jit_compare_exact", ``jit_inexact_cmp PGt (NInt 9007199254740993) (NFloat (buriJitFloat$of_Z 9007199254740992)) = T /\
 jit_inexact_cmp PEqual (NInt 9007199254740993) (NFloat (buriJitFloat$of_Z 9007199254740992)) = F``),
 ("jit_byte_strings", ``!sealed s.
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt 255)] s = ret (VStr [255]) s /\
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt 256)] s = ret (VStr [196; 128]) s /\
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt 955)] s = ret (VStr [206; 187]) s /\
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt 8364)] s = ret (VStr [226; 130; 172]) s /\
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt 128512)] s = ret (VStr [240; 159; 152; 128]) s /\
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt 55296)] s = dom PNToString /\
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt 1114112)] s = dom PNToString /\
 rule_n_to_string_r (jit_rules sealed) [VNum (NInt (-1))] s = dom PNToString``),
 ("jit_n_to_string_agrees", ``!z.
 jit_char_text z = utf8_of z``),
 ("jit_writes_checked", ``!sealed args s.
 rule_write_byte_r (jit_rules sealed) args s = rule_write_byte args s``),
 ("jit_no_partial", ``!sealed g args k s ps b.
 lookup g s.gfuns = SOME (FUser ps b) ==> LENGTH args <> LENGTH ps ==>
 call_named_r (jit_rules sealed) jit_profile g args k s = MTau (<| ctl := Throw XArity; kont := k; mem := s |>)``),
 ("jit_resources_catchable", ``!sealed k s.
 next_r (jit_rules sealed) jit_profile (<| ctl := Fail RStack; kont := k; mem := s |>)
 = MTau (<| ctl := Throw (XUser (of_string "stack overflow")); kont := k; mem := s |>)``),
 ("jit_defun_fixed_refused", ``!sealed rho ps b k s.
 eval_move_r (jit_rules sealed) jit_profile rho (EDefun (of_string "hd") ps b) k s
 = MTau (<| ctl := Throw XBadDefinition; kont := k; mem := s |>)``),
 ("jit_defun_sealed_refused", ``!sealed f rho ps b k s.
 EXISTS (text_eqb f) sealed = T ==>
 eval_move_r (jit_rules sealed) jit_profile rho (EDefun f ps b) k s
 = MTau (<| ctl := Throw XBadDefinition; kont := k; mem := s |>)``),
 ("jit_port_prims_partition", ``!hash.
 EVERY (\nm. IS_SOME (jit_port_prims_proposed hash (of_string nm)) <>
             EXISTS (\entry. nm = entry) (MAP FST jit_port_prims_residual))
   (port_prims_census ++ ["shen-jit.inlined?"; "shen-jit.arity?"]) = T``),
 ("jit_port_prims_arity", ``!hash.
 EVERY (\(nm,n,r).
   EXISTS (\(nm',opid,a). nm = nm' /\ a = n) buriJitMachine$prim_table /\
   ~EXISTS (\p. nm = prim_name p) all_prims) (jit_port_prim_table hash) = T``),
 ("jit_port_prims_off", ``!sealed g. (jit_rules sealed).port_prim g = NONE``),
 ("pp_symbolp_ok", ``!h s.
 pcall h "shen-jit.symbol?" jit_profile [sym "a"] s = SOME (ret (VBool T) s) /\
 pcall h "shen-jit.symbol?" jit_profile [VBool T] s = SOME (ret (VBool F) s)``),
 ("pp_integerp_ok", ``!h s.
 pcall h "shen-jit.integer?" jit_profile [VNum (NInt 3)] s = SOME (ret (VBool T) s) /\
 pcall h "shen-jit.integer?" jit_profile [VNum (NFloat 4613937818241073152)] s = SOME (ret (VBool T) s) /\
 pcall h "shen-jit.integer?" jit_profile [VNum (NFloat 4602678819172646912)] s = SOME (ret (VBool F) s)``),
 ("pp_append_ok", ``!h s.
 pcall h "shen-jit.append" jit_profile [VCons (VNum (NInt 1)) (VCons (VNum (NInt 2)) VNil); VCons (VNum (NInt 3)) VNil] s
 = SOME (ret (VCons (VNum (NInt 1)) (VCons (VNum (NInt 2)) (VCons (VNum (NInt 3)) VNil))) s) /\
 pcall h "shen-jit.append" jit_profile [VNum (NInt 1); VNil] s = SOME (pp_raise "attempt to append a non-list")``),
 ("pp_absvector3_ok", ``!h a b c s.
 pcall h "shen-jit.absvector3" jit_profile [a; b; c] s
 = SOME (ret (VVec (LENGTH s.heap)) (s with heap := s.heap ++ [[a; b; c]]))``),
 ("pp_filled_vector_ok", ``!h x s.
 pcall h "shen-jit.filled-vector" jit_profile [VNum (NInt 2); x] s
 = SOME (ret (VVec (LENGTH s.heap)) (s with heap := s.heap ++ [[x; x]])) /\
 pcall h "shen-jit.filled-vector" jit_profile [VNum (NInt (-1)); x] s = SOME (pp_raise "shen-jit.filled-vector: not a valid length")``),
 ("pp_taggedp_ok", ``!h.
 pcall h "shen-jit.tagged?" jit_profile [VVec 0; sym "tuple"] s_tag = SOME (ret (VBool T) s_tag) /\
 pcall h "shen-jit.tagged?" jit_profile [VVec 0; sym "vector"] s_tag = SOME (ret (VBool F) s_tag) /\
 pcall h "shen-jit.tagged?" jit_profile [VNil; sym "tuple"] s_tag = SOME (ret (VBool F) s_tag) /\
 pcall h "shen-jit.tagged?" jit_profile [VVec 2; VCons VNil VNil] s_tag = SOME (PDone (OWrong (of_string "identity-undefined")))``),
 ("pp_vectorp_ok", ``!h.
 pcall h "shen-jit.vector?" jit_profile [VVec 1] s_tag = SOME (ret (VBool T) s_tag) /\
 pcall h "shen-jit.vector?" jit_profile [VVec 0] s_tag = SOME (ret (VBool F) s_tag) /\
 pcall h "shen-jit.vector?" jit_profile [sym "a"] s_tag = SOME (ret (VBool F) s_tag)``),
 ("pp_symbol_kind_ok", ``!h s.
 pcall h "shen-jit.symbol-kind" jit_profile [sym "X"] s = SOME (ret (VNum (NInt 2)) s) /\
 pcall h "shen-jit.symbol-kind" jit_profile [sym "foo"] s = SOME (ret (VNum (NInt 1)) s) /\
 pcall h "shen-jit.symbol-kind" jit_profile [sym "12"] s = SOME (ret (VNum (NInt 0)) s) /\
 pcall h "shen-jit.symbol-kind" jit_profile [VStr (of_string "X")] s = SOME (ret (VNum (NInt 0)) s)``),
 ("pp_samep_ok", ``!h s.
 pcall h "shen-jit.same?" jit_profile [sym "a"; sym "a"] s = SOME (ret (VBool T) s) /\
 pcall h "shen-jit.same?" jit_profile [VVec 0; VVec 1] s = SOME (ret (VBool F) s) /\
 pcall h "shen-jit.same?" jit_profile [VNum (NInt 1); sym "a"] s = SOME (ret (VBool F) s) /\
 pcall h "shen-jit.same?" jit_profile [VStr []; VStr []] s = SOME (PDone (OWrong (of_string "identity-undefined")))``),
 ("pp_char_streams_ok", ``!h v w s.
 pcall h "char-stream?" jit_profile [v] s = SOME (ret (VBool F) s) /\
 pcall h "read-unit-string" jit_profile [v] s = SOME (pp_raise "character streams are not supported") /\
 pcall h "write-string" jit_profile [v; w] s = SOME (pp_raise "character streams are not supported")``),
 ("pp_hash_ok", ``!h a s.
 h s.heap a = 7 ==>
 pcall h "shen-jit.hash" jit_profile [a; VNum (NInt 5)] s = SOME (ret (VNum (NInt 2)) s) /\
 pcall h "shen-jit.hash" jit_profile [a; VNum (NInt 7)] s = SOME (ret (VNum (NInt 1)) s) /\
 pcall h "shen-jit.hash" jit_profile [a; VNum (NInt 0)] s = SOME (pp_raise "hash: not a valid bound")``),
 ("pp_decimal_ok", ``!h s.
 pcall h "shen-jit.decimal" jit_profile [VStr (of_string "15"); VNum (NInt 1)] s
 = SOME (ret (VNum (NFloat (buriJitFloat$of_Z 150))) s) /\
 pcall h "shen-jit.decimal" jit_profile [VStr (of_string "1.5e2"); VNum (NInt 0)] s
 = SOME (ret (VNum (NFloat (buriJitFloat$of_Z 150))) s)``),
 ("pp_dict_ok", ``pcall hash0 "shen-jit.dict-find" jit_profile [VVec 0; sym "a"] d0 = SOME (ret VNil d0) /\
 pcall hash0 "shen-jit.dict-put" jit_profile [VVec 0; sym "a"; VNum (NInt 1)] d0 = SOME (ret (VNum (NInt 1)) d1) /\
 pcall hash0 "shen-jit.dict-put" jit_profile [VVec 0; sym "a"; VNum (NInt 9)] d1 = SOME (ret (VNum (NInt 9)) d1') /\
 pcall hash0 "shen-jit.dict-find" jit_profile [VVec 0; sym "a"] d1 = SOME (ret (VCons (sym "a") (VNum (NInt 1))) d1) /\
 pcall hash0 "shen-jit.dict-remove" jit_profile [VVec 0; sym "a"] d1 = SOME (ret (sym "a") d1_removed) /\
 pcall hash0 "shen-jit.dict-remove" jit_profile [VVec 0; sym "z"] d1 = SOME (ret (sym "z") d1) /\
 pcall hash0 "shen-jit.dict-entries" jit_profile [VVec 0] d1 = SOME (ret (VCons (VCons (sym "a") (VNum (NInt 1))) VNil) d1) /\
 pcall hash0 "shen-jit.dict-put" jit_profile [VVec 0; sym "b"; VNum (NInt 2)] d1 = SOME (ret (VNum (NInt 2)) d2) /\
 pcall hash0 "shen-jit.dict-find" jit_profile [VNil; sym "a"] d1 = SOME (pp_raise "not a dictionary")``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL JitProfile.JitProfile." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitProfile.JitProfile." goals;
val _ = export_theory();
