open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory sumTheory buriJitBytecodeTheory buriJitFloatTheory
     buriJitMachineTheory buriJitDisplayTheory buriJitLoaderTheory
     buriJitMemoryTheory buriJitPrimitivesTheory buriJitRunTheory;
val _ = new_theory "buriJitMeta";

(* Historical JitBytecode model only. *)
Inductive step:
  (!e pt m m'. next e pt m = MTau m' ==> step e pt m NONE m') /\
  (!e pt m q k r. next e pt m = MIO q k ==> step e pt m (SOME (q,r)) (k r))
End
Definition final_in_def:
 final_in e pt m out = (?m'. next e pt m = MFinal out m')
End
Definition stuck_in_def:
 stuck_in e pt m w = (next e pt m = MStuck w)
End

val goals = [
 ("step_deterministic_tau", ``!E pt m m1 m2.
 step E pt m NONE m1 ==> step E pt m NONE m2 ==> m1 = m2``),
 ("step_deterministic_io", ``!E pt m q1 q2 r1 r2 m1 m2.
 step E pt m (SOME (q1, r1)) m1 ==> step E pt m (SOME (q2, r2)) m2 ==> q1 = q2 /\ (r1 = r2 ==> m1 = m2)``),
 ("step_tau_excludes_io", ``!E pt m m1 q r m2.
 step E pt m NONE m1 ==> step E pt m (SOME (q, r)) m2 ==> F``),
 ("move_classification", ``!E pt m.
 (?m'. next E pt m = MTau m') \/
 (?q k. next E pt m = MIO q k) \/
 (?obj m'. next E pt m = MFinal obj m') \/
 (?w. next E pt m = MStuck w)``),
 ("final_not_stuck", ``!E pt m obj w. final_in E pt m obj ==> stuck_in E pt m w ==> F``),
 ("step_not_stuck", ``!E pt m l m' w. step E pt m l m' ==> stuck_in E pt m w ==> F``),
 ("final_unique", ``!E pt m o1 o2. final_in E pt m o1 ==> final_in E pt m o2 ==> o1 = o2``),
 ("excluded_prims_stuck", ``!E pt m d p args.
 is_excluded p = T ==> prim_step E pt m d p args = MStuck (RExcluded p)``),
 ("next_empty_rest", ``!E pt m. m.m_rest = [] ==> next E pt m = MStuck RFallOff``),
 ("tget_tset_same", ``!k (x : 'a) m. tget k (tset k x m) = SOME x``),
 ("tget_leaf", ``!k. tget k (Leaf : 'a trie) = NONE``),
 ("tget_tset_other", ``!k j (x : 'a) m.
 k <> j ==> tget k (tset j x m) = tget k m``),
 ("move_writes", ``!E pt m d s v r.
 m.m_rest = IMove d s :: r ==> sread (set_rest m r) s = SOME v ==>
 ?m'. next E pt m = MTau m' /\ m'.m_rest = r /\
   tget (skey (m.m_fp + d)) (m'.m_stack) = SOME v``),
 ("jump_if_false_requires_boolean", ``!E pt m obj l r v.
 m.m_rest = IJumpIfFalse obj l :: r ==>
 read_op (set_rest m r) obj = SOME v ==>
 (!b. v <> VBool b) ==>
 next E pt m = raise_v (set_rest m r) "~S is not a boolean" v``),
 ("return_at_top", ``!m v. m.m_conts = [] ==> do_return m v = MFinal (FReturn v) m``),
 ("raise_no_handler_final", ``!m msg v.
 m.m_handlers = [] ==> ?e m'. raise m msg v = MFinal (FError e) m'``),
 ("install_sealed_refused", ``!pt m d name c.
 tget name (m.m_sealed) = SOME () ==>
 install pt m d (VPair (VSym S_defun) (VPair (VSym name) (VPair c VNil))) =
   raise_v m "~S is sealed and cannot be redefined" (VSym name)``),
 ("write_bytes_io", ``!E pt m d l i n ls h.
 tget ls (m.m_heap) = SOME (OStream h SOut T) ==>
 (0 <= i) ==> (0 < n) ==> (i + n <= & (LENGTH (bytes_of m l))) ==>
 ?k. prim_step E pt m d PWriteBytes [VBytes l; VFix i; VFix n; VStream ls] =
   MIO (JWrites h (TAKE (Num n) (DROP (Num i) (bytes_of m l)))) k /\
   k JDone = set_stack m (swrite m d (VFix n)) /\
   k JFailed = case raise_s m "shen-jit.write-bytes: the write failed" of MTau m' => m' | _ => m``),
 ("write_bytes_empty", ``!E pt m d l i ls h.
 tget ls (m.m_heap) = SOME (OStream h SOut T) ==>
 (0 <= i /\ i <= & (LENGTH (bytes_of m l))) ==>
 prim_step E pt m d PWriteBytes [VBytes l; VFix i; VFix 0; VStream ls] = ret_to m d (VFix 0)``),
 ("read_byte_error_raises", ``!E pt m d ls h.
 tget ls (m.m_heap) = SOME (OStream h SIn T) ==>
 ?k. prim_step E pt m d PReadByte [VStream ls] = MIO (JRead h) k /\
   k JEof = set_stack m (swrite m d (VFix (~1))) /\
   k JReadFailed = case raise_s m "read-byte: the read failed" of MTau m' => m' | _ => m``),
 ("n_to_string_utf8", ``!E pt m d.
 prim_step E pt m d PNString [VFix 255] = ret_to m d (VStr (MAP binary_of_num [255])) /\
 prim_step E pt m d PNString [VFix 955] = ret_to m d (VStr (MAP binary_of_num [206; 187])) /\
 prim_step E pt m d PNString [VFix 128512] = ret_to m d (VStr (MAP binary_of_num [240; 159; 152; 128])) /\
 prim_step E pt m d PNString [VFix 55296] =
   raise_v m "n->string: ~S is not a byte or a Unicode scalar value" (VFix 55296)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso
    type_vars_in_term tm = (if String.isPrefix "tget_" id then [alpha] else [])
 then print ("BURI_GOAL JitMeta.JitMeta." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "JitMeta.JitMeta." goals;
val _ = export_theory();
