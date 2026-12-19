open HolKernel Parse boolLib bossLib arithmeticTheory listTheory integerTheory
     stringTheory optionTheory buriObservationTheory buriKLSyntaxTheory
     buriKLValueTheory buriKLParseTheory;
val _ = new_theory "buriKLPrimitives";

(* Direct typed translation of the primitive contracts in KLSemantics.v.
   These definitions preserve the source branches.  No theorem below is
   proved in this file. *)
Datatype:
 pout = ORet value store | OThrow kl_exn | OEval expr | OFail resource | OWrong (num list)
End
Datatype:
 presult = PDone pout | PIO request (response -> pout)
End
Definition ret_def:
 ret v s = PDone (ORet v s)
End
Definition throw_def:
 throw x = PDone (OThrow x)
End
Definition dom_def:
 dom p = PDone (OThrow (XPrim p))
End
Definition nth_opt_def:
 (nth_opt [] n = NONE) /\
 (nth_opt (x::xs) 0 = SOME x) /\
 (nth_opt (x::xs) (SUC n) = nth_opt xs n)
End
Definition io_fail_def:
 io_fail r = case r of RFailed e => OThrow (XIO e) | _ => OThrow (XIO EProtocol)
End
Definition rule_intern_def:
 rule_intern args s = case args of
   [VStr t] => ret (if text_eqb t (kw "true") then VBool T
                    else if text_eqb t (kw "false") then VBool F else VSym t) s
 | _ => dom PIntern
End
Definition rule_pos_def:
 rule_pos args s = case args of
   [VStr t; VNum (NInt z)] => if 0 <= z /\ z < & (LENGTH t) then
      case nth_opt t (Num z) of SOME c => ret (VStr [c]) s | NONE => throw XBounds
    else throw XBounds
 | _ => dom PPos
End
Definition rule_tlstr_def:
 rule_tlstr args s = case args of
   [VStr (_::t)] => ret (VStr t) s | [VStr []] => throw XBounds | _ => dom PTlstr
End
Definition rule_cn_def:
 rule_cn args s = case args of [VStr a;VStr b] => ret (VStr (a++b)) s | _ => dom PCn
End
Definition rule_str_def:
 rule_str P args s = case args of
   [VNum (NInt z)] => ret (VStr (dec_text z)) s
 | [VNum (NFloat f)] => ret (VStr (P.float_text f)) s
 | [VSym x] => ret (VStr x) s | [VBool b] => ret (VStr (bool_text b)) s
 | [v] => (case P.str_other v of SOME t => ret (VStr t) s | NONE => dom PStr)
 | _ => dom PStr
End
Definition rule_stringp_def:
 rule_stringp args s = case args of [VStr _] => ret (VBool T) s | [_] => ret (VBool F) s | _ => dom PStringP
End
Definition rule_n_to_string_def:
 rule_n_to_string args s = case args of
  [VNum (NInt z)] => if scalar_ok z then ret (VStr [Num z]) s else dom PNToString
 | _ => dom PNToString
End
Definition rule_string_to_n_def:
 rule_string_to_n args s = case args of
  [VStr (c::_)] => ret (VNum (NInt (&c))) s | [VStr []] => throw XBounds | _ => dom PStringToN
End
Definition rule_set_def:
 rule_set args s = case args of
  [VSym x;v] => ret v (s with gvals := (x,v)::s.gvals) | _ => dom PSet
End
Definition rule_value_def:
 rule_value args s = case args of
  [VSym x] => (case lookup x s.gvals of SOME v => ret v s | NONE => throw (XUnboundGlobal x))
 | _ => dom PValue
End
Definition rule_simple_error_def:
 rule_simple_error args (s:store) = case args of [VStr t] => throw (XUser t) | _ => dom PSimpleError
End
Definition rule_error_to_string_def:
 rule_error_to_string P args s = case args of
  [VExn (XUser t)] => ret (VStr t) s | [VExn x] => ret (VStr (P.sys_message x)) s
 | _ => dom PErrorToString
End
Definition rule_cons_def:
 rule_cons args s = case args of [a;b] => ret (VCons a b) s | _ => dom PCons
End
Definition rule_hd_def:
 rule_hd args s = case args of [VCons a _] => ret a s | _ => dom PHd
End
Definition rule_tl_def:
 rule_tl args s = case args of [VCons _ d] => ret d s | _ => dom PTl
End
Definition rule_consp_def:
 rule_consp args s = case args of [VCons _ _] => ret (VBool T) s | [_] => ret (VBool F) s | _ => dom PConsP
End
Definition rule_equal_def:
 rule_equal P args s = case args of
  [a;b] => (case kl_eq P s.heap a b of SOME r => ret (VBool r) s | NONE => PDone (OWrong (kw "equality-undefined")))
 | _ => dom PEqual
End
Definition rule_eval_kl_def:
 rule_eval_kl args (s:store) = case args of [d] => (case parse [] d of SOME e => PDone (OEval e) | NONE => throw XEvalKL) | _ => dom PEvalKL
End
Definition rule_absvectorp_def:
 rule_absvectorp args s = case args of [VVec _] => ret (VBool T) s | [_] => ret (VBool F) s | _ => dom PAbsvectorP
End
Definition rule_absvector_def:
 rule_absvector P args s = case args of
  [VNum (NInt z)] => if z < 0 then dom PAbsvector else if alloc_ok P s.heap (Num z)
    then ret (VVec (LENGTH s.heap)) (s with heap := s.heap ++ [REPLICATE (Num z) P.absvector_fill])
    else PDone (OFail RHeap)
 | _ => dom PAbsvector
End
Definition rule_address_set_def:
 rule_address_set args s = case args of
  [VVec l;VNum (NInt z);x] => (case nth_opt s.heap l of
    SOME cells => if 0 <= z /\ z < &(LENGTH cells) then
      ret (VVec l) (s with heap := replace_nth l (replace_nth (Num z) x cells) s.heap)
      else throw XBounds
  | _ => PDone (OWrong (kw "dangling-location")))
 | _ => dom PAddressSet
End
Definition rule_address_get_def:
 rule_address_get args s = case args of
  [VVec l;VNum (NInt z)] => (case nth_opt s.heap l of
    SOME cells => if 0 <= z then case nth_opt cells (Num z) of SOME v => ret v s | NONE => throw XBounds else throw XBounds
  | _ => PDone (OWrong (kw "dangling-location")))
 | _ => dom PAddressGet
End
Definition rule_write_byte_def:
 rule_write_byte args s = case args of
  [VNum (NInt b);VStream h] => if 0 <= b /\ b < 256 then
    PIO (QWrite h [Num b]) (\r. case r of
      RWrote n => if n = 1 then ORet (VNum (NInt b)) s else if n = 0 then OThrow (XIO EShortWrite) else OThrow (XIO EProtocol)
    | _ => io_fail r) else dom PWriteByte
 | _ => dom PWriteByte
End
Definition rule_read_byte_def:
 rule_read_byte args s = case args of
  [VStream h] => PIO (QRead h 1) (\r. case r of
    RRead [b] => if b < 256 then ORet (VNum (NInt (&b))) s else OThrow (XIO EProtocol)
  | RRead [] => ORet (VNum (NInt (-1))) s | REof => ORet (VNum (NInt (-1))) s | _ => io_fail r)
 | _ => dom PReadByte
End
Definition rule_open_def:
 rule_open args s = case args of
  [VStr path;VSym d] => if text_eqb d (kw "in") then PIO (QOpen path DIn) (\r. case r of ROpened h => ORet (VStream h) s | _ => io_fail r)
    else if text_eqb d (kw "out") then PIO (QOpen path DOut) (\r. case r of ROpened h => ORet (VStream h) s | _ => io_fail r)
    else dom POpen
 | _ => dom POpen
End
Definition rule_close_def:
 rule_close args s = case args of
  [VStream h] => PIO (QClose h) (\r. case r of RClosed => ORet VNil s | _ => io_fail r)
 | _ => dom PClose
End
Definition rule_get_time_def:
 rule_get_time P args s = case args of
  [VSym k] => PIO (QTime k) (\r. case r of RTime z => (case P.time_value k z of SOME n => ORet (VNum n) s | NONE => OThrow (XPrim PGetTime)) | _ => io_fail r)
 | _ => dom PGetTime
End
Definition rule_numberp_def:
 rule_numberp args s = case args of [VNum _] => ret (VBool T) s | [_] => ret (VBool F) s | _ => dom PNumberP
End
Definition rule_arith_def:
 rule_arith P p f args s = case args of
  [VNum a;VNum b] => (case int_or P p f a b of SOME n => ret (VNum n) s | NONE => dom p)
 | _ => dom p
End
Definition rule_div_def:
 rule_div P args s = case args of
  [VNum a;VNum b] => (case num_div P a b of NONE => throw XDivZero | SOME (SOME n) => ret (VNum n) s | SOME NONE => dom PDiv)
 | _ => dom PDiv
End
Definition rule_cmp_def:
 rule_cmp P p args s = case args of [VNum a;VNum b] => ret (VBool (num_cmp P p a b)) s | _ => dom p
End
Definition prim_rule_def:
 prim_rule P p args s = case p of
  PIntern => rule_intern args s | PPos => rule_pos args s | PTlstr => rule_tlstr args s | PCn => rule_cn args s
 | PStr => rule_str P args s | PStringP => rule_stringp args s | PNToString => rule_n_to_string args s
 | PStringToN => rule_string_to_n args s | PSet => rule_set args s | PValue => rule_value args s
 | PSimpleError => rule_simple_error args s | PErrorToString => rule_error_to_string P args s
 | PCons => rule_cons args s | PHd => rule_hd args s | PTl => rule_tl args s | PConsP => rule_consp args s
 | PEqual => rule_equal P args s | PEvalKL => rule_eval_kl args s | PAbsvector => rule_absvector P args s
 | PAddressSet => rule_address_set args s | PAddressGet => rule_address_get args s
 | PAbsvectorP => rule_absvectorp args s | PWriteByte => rule_write_byte args s
 | PReadByte => rule_read_byte args s | POpen => rule_open args s | PClose => rule_close args s
 | PGetTime => rule_get_time P args s
 | PAdd => rule_arith P PAdd ($+) args s | PSub => rule_arith P PSub ($-) args s
 | PMul => rule_arith P PMul ($* ) args s | PDiv => rule_div P args s
 | PGt => rule_cmp P PGt args s | PLt => rule_cmp P PLt args s | PGe => rule_cmp P PGe args s
 | PLe => rule_cmp P PLe args s | PNumberP => rule_numberp args s
End
val _ = export_theory();
