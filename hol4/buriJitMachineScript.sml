open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriJitBytecodeTheory;
val _ = new_theory "buriJitMachine";

(* JitBytecode.v through of_list. Use num for N in machine arithmetic,
   retaining binary_nat at the symbol codec boundary. *)
Type text = “:binary_nat list”
Definition binary_of_num_def:
 (binary_of_num 0 = NZero) /\
 (binary_of_num (SUC n) = NPos (succ_pos (binary_of_num n)))
End
Definition t_def:
 t (s:string) = MAP (binary_of_num o ORD) s
End
Definition sym_def:
 sym s = sym_of_text (t s)
End

Definition S_move_def:
 S_move = sym "move"
End
Definition S_const_def:
 S_const = sym "const"
End
Definition S_capture_def:
 S_capture = sym "capture"
End
Definition S_closure_def:
 S_closure = sym "closure"
End
Definition S_prim_def:
 S_prim = sym "prim"
End
Definition S_label_def:
 S_label = sym "label"
End
Definition S_jump_def:
 S_jump = sym "jump"
End
Definition S_jump_if_false_def:
 S_jump_if_false = sym "jump-if-false"
End
Definition S_call_def:
 S_call = sym "call"
End
Definition S_call_sealed_def:
 S_call_sealed = sym "call-sealed"
End
Definition S_call_value_def:
 S_call_value = sym "call-value"
End
Definition S_tail_call_def:
 S_tail_call = sym "tail-call"
End
Definition S_tail_call_sealed_def:
 S_tail_call_sealed = sym "tail-call-sealed"
End
Definition S_tail_call_value_def:
 S_tail_call_value = sym "tail-call-value"
End
Definition S_return_def:
 S_return = sym "return"
End
Definition S_push_handler_def:
 S_push_handler = sym "push-handler"
End
Definition S_pop_handler_def:
 S_pop_handler = sym "pop-handler"
End
Definition S_exception_def:
 S_exception = sym "exception"
End
Definition S_entry_def:
 S_entry = sym "entry"
End
Definition S_jump_unless_entry_def:
 S_jump_unless_entry = sym "jump-unless-entry"
End
Definition S_inline_def:
 S_inline = sym "inline"
End
Definition S_code_def:
 S_code = sym "code"
End
Definition S_defun_def:
 S_defun = sym "defun"
End
Definition S_run_def:
 S_run = sym "run"
End
Definition S_unix_def:
 S_unix = sym "unix"
End
Definition S_in_def:
 S_in = sym "in"
End
Definition S_out_def:
 S_out = sym "out"
End
Definition S_shen_fail__def:
 S_shen_fail_ = sym "shen.fail!"
End
Definition S__home_directory__def:
 S__home_directory_ = sym "*home-directory*"
End

Datatype:
 jitval = VFix int | VReal num | VSym positive | VBool bool | VNil
 | VCleared | VStr text | VPair jitval jitval
 | VVec positive | VBytes positive | VClo positive
 | VExn positive | VStream positive | VPvar int
End

Datatype:
 prim = PAdd | PSub | PMul | PDiv | PLt | PGt | PLe | PGe | PEq | PNumberp
 | PCons | PHd | PTl | PConsp | PCn | PPos | PTlstr | PStr | PStringp
 | PNString | PStringN | PIntern | PAbsvector | PAbsvectorp
 | PGetAddress | PSetAddress | PSet | PValue | PSimpleError
 | PErrorToString | PEvalKl | PGetTime | POpen | PClose | PReadByte
 | PWriteByte | PCharStreamp | PReadUnitString | PWriteString
 | PInstall | PSymbolp | PHash | PExit | PSymbolKind | PFilledVector
 | PDictFind | PDictPut | PDictRemove | PDictEntries | PTaggedp
 | PSealedp | PSealing | PInlineBody | PVectorp | PAbsvector3 | PQuietp
 | PMarkToplevel | PTraceText | PBacktrace | PReadFile | PIntegerp | PAppend
 | PArityp | PInlinedp | PSaveExecutable
 | PBytesNew | PBytesp | PBytesLength | PU8 | PU16 | PU32 | PSetU8 | PSetU16 | PSetU32
 | PStringBytes | PBytesString | PCopyBytes
 | PBitAnd | PBitOr | PBitXor | PBitNot | PShiftLeft | PShiftRight
 | PRotate32 | PBswap32 | PPopcount | PClz | PCtz | PDecimal
 | PPvar | PPvarp | PPvarOffset | PDeref | PSamep
 | PThread | PForeign | PPointerp | PPointerKind | PPointerAddress | PBytesPointer
 | PPointerString | PPointerBytes | PErrno | PCErrno | PPointerKill
 | PS32 | PS64 | PF32 | PF64 | PSetS32 | PSetS64 | PSetF32 | PSetF64
 | PPointerSized | PSetPointer | PPointerGuard | PPointerOwner | PPointersDead | PPointerReadOnly
 | PCollect | PWriteBytes
 | PRaiseCond
End
Definition prim_table_def:
 prim_table : (string # prim # num) list =
 [("+",PAdd,2);("-",PSub,2);("*",PMul,2);("/",PDiv,2);("<",PLt,2);(">",PGt,2);("<=",PLe,2);(">=",PGe,2)
 ;("=",PEq,2);("number?",PNumberp,1);("cons",PCons,2);("hd",PHd,1);("tl",PTl,1);("cons?",PConsp,1)
 ;("cn",PCn,2);("pos",PPos,2);("tlstr",PTlstr,1);("str",PStr,1);("string?",PStringp,1)
 ;("n->string",PNString,1);("string->n",PStringN,1);("intern",PIntern,1);("absvector",PAbsvector,1)
 ;("absvector?",PAbsvectorp,1);("<-address",PGetAddress,2);("address->",PSetAddress,3);("set",PSet,2)
 ;("value",PValue,1);("simple-error",PSimpleError,1);("error-to-string",PErrorToString,1)
 ;("eval-kl",PEvalKl,1);("get-time",PGetTime,1);("open",POpen,2);("close",PClose,1)
 ;("read-byte",PReadByte,1);("write-byte",PWriteByte,2);("char-stream?",PCharStreamp,1)
 ;("read-unit-string",PReadUnitString,1);("write-string",PWriteString,2)
 ;("shen-jit.install",PInstall,1);("shen-jit.symbol?",PSymbolp,1);("shen-jit.hash",PHash,2)
 ;("shen-jit.exit",PExit,1);("shen-jit.symbol-kind",PSymbolKind,1)
 ;("shen-jit.filled-vector",PFilledVector,2);("shen-jit.dict-find",PDictFind,2)
 ;("shen-jit.dict-put",PDictPut,3);("shen-jit.dict-remove",PDictRemove,2)
 ;("shen-jit.dict-entries",PDictEntries,1);("shen-jit.tagged?",PTaggedp,2)
 ;("shen-jit.sealed?",PSealedp,1);("shen-jit.sealing",PSealing,1);("shen-jit.inline-body",PInlineBody,1)
 ;("shen-jit.vector?",PVectorp,1);("shen-jit.absvector3",PAbsvector3,3);("shen-jit.quiet?",PQuietp,0)
 ;("shen-jit.mark-toplevel",PMarkToplevel,0);("shen-jit.trace-text",PTraceText,1)
 ;("shen-jit.backtrace",PBacktrace,0);("shen-jit.read-file",PReadFile,2);("shen-jit.integer?",PIntegerp,1)
 ;("shen-jit.append",PAppend,2);("shen-jit.arity?",PArityp,2);("shen-jit.inlined?",PInlinedp,2)
 ;("shen-jit.save-executable",PSaveExecutable,2);("shen-jit.bytes",PBytesNew,1);("shen-jit.bytes?",PBytesp,1)
 ;("shen-jit.bytes-length",PBytesLength,1);("shen-jit.u8",PU8,2);("shen-jit.u16",PU16,2);("shen-jit.u32",PU32,2)
 ;("shen-jit.u8!",PSetU8,3);("shen-jit.u16!",PSetU16,3);("shen-jit.u32!",PSetU32,3)
 ;("shen-jit.s32",PS32,2);("shen-jit.s64",PS64,2);("shen-jit.f32",PF32,2);("shen-jit.f64",PF64,2)
 ;("shen-jit.s32!",PSetS32,3);("shen-jit.s64!",PSetS64,3);("shen-jit.f32!",PSetF32,3);("shen-jit.f64!",PSetF64,3)
 ;("shen-jit.string->bytes",PStringBytes,1);("shen-jit.bytes->string",PBytesString,3)
 ;("shen-jit.copy-bytes",PCopyBytes,5);("shen-jit.bit-and",PBitAnd,2);("shen-jit.bit-or",PBitOr,2)
 ;("shen-jit.bit-xor",PBitXor,2);("shen-jit.bit-not",PBitNot,1);("shen-jit.shift-left",PShiftLeft,2)
 ;("shen-jit.shift-right",PShiftRight,2);("shen-jit.rotate32",PRotate32,2);("shen-jit.bswap32",PBswap32,1)
 ;("shen-jit.popcount",PPopcount,1);("shen-jit.clz",PClz,1);("shen-jit.ctz",PCtz,1);("shen-jit.decimal",PDecimal,2)
 ;("shen-jit.pvar",PPvar,1);("shen-jit.pvar?",PPvarp,1);("shen-jit.pvar-offset",PPvarOffset,1)
 ;("shen-jit.deref",PDeref,3);("shen-jit.same?",PSamep,2);("shen-jit.thread",PThread,1)
 ;("shen-jit.foreign",PForeign,2);("shen-jit.pointer?",PPointerp,1);("shen-jit.pointer-kind",PPointerKind,1)
 ;("shen-jit.pointer-address",PPointerAddress,1);("shen-jit.bytes->pointer",PBytesPointer,3)
 ;("shen-jit.pointer->string",PPointerString,1);("shen-jit.pointer->bytes",PPointerBytes,3)
 ;("shen-jit.errno",PErrno,0);("shen-jit.c-errno",PCErrno,0);("shen-jit.pointer-kill",PPointerKill,1)
 ;("shen-jit.pointer-sized",PPointerSized,2);("shen-jit.pointer!",PSetPointer,3)
 ;("shen-jit.pointer-guard",PPointerGuard,2);("shen-jit.pointer-owner",PPointerOwner,1)
 ;("shen-jit.pointers-dead",PPointersDead,0);("shen-jit.pointer-read-only",PPointerReadOnly,1)
 ;("shen-jit.collect",PCollect,0);("shen-jit.write-bytes",PWriteBytes,4)
 ;("raise-cond",PRaiseCond,0)]
End

Datatype:
 operand = OSlot num | OConst num
End

Datatype:
 instr = IMove num num | IConst num num | ICapture num num
 | IClosure num num (num list) | IPrim num prim (operand list)
 | ILabel num | IJump num | IJumpIfFalse operand num
 | ICall num num positive num | ICallSealed num num positive num
 | ICallValue num num num | ITail num positive num | ITailSealed num positive num
 | ITailValue num num | IReturn operand | IPushHandler num | IPopHandler
 | IException num | IEntry num num | IJumpUnlessEntry num num num | IInline positive num
End

Datatype:
 code = Code jitval num ((num # num) option) num (jitval list) (instr list) (code list) jitval
End
Definition code_name_def:
 code_name (Code x _ _ _ _ _ _ _) = x
End
Definition code_arity_def:
 code_arity (Code _ x _ _ _ _ _ _) = x
End
Definition code_entry_def:
 code_entry (Code _ _ x _ _ _ _ _) = x
End
Definition code_frame_def:
 code_frame (Code _ _ _ x _ _ _ _) = x
End
Definition code_consts_def:
 code_consts (Code _ _ _ _ x _ _ _) = x
End
Definition code_ins_def:
 code_ins (Code _ _ _ _ _ x _ _) = x
End
Definition code_codes_def:
 code_codes (Code _ _ _ _ _ _ x _) = x
End
Definition code_inline_def:
 code_inline (Code _ _ _ _ _ _ _ x) = x
End

Datatype:
 stream_dir = SIn | SOut
End
Datatype:
 obj = OVec (jitval list) | OBytes (num list) | OClo code (jitval list)
     | OExn text jitval | OStream num stream_dir bool
End
Datatype:
 cont = <| k_code : code; k_rest : instr list; k_dst : num; k_window : num |>
End
Datatype:
 handler = <| h_code : code; h_label : num; h_fp : num;
              h_conts : cont list; h_quiet : bool |>
End
Datatype:
 machine = <| m_stack : jitval trie; m_fp : num; m_code : code; m_rest : instr list;
              m_conts : cont list; m_handlers : handler list; m_exn : jitval;
              m_heap : obj trie; m_next : positive;
              m_gval : jitval trie; m_gfun : jitval trie; m_sealed : unit trie;
              m_seal_user : bool; m_allocs : num |>
End
Datatype:
 env = <| e_oom : num -> bool; e_stack : num -> bool; e_hash : text -> int |>
End
Definition Cont_def:
 Cont code rest dst window =
   <| k_code := code;
      k_rest := rest;
      k_dst := dst;
      k_window := window |>
End
Definition Handler_def:
 Handler code label fp conts quiet =
   <| h_code := code;
      h_label := label;
      h_fp := fp;
      h_conts := conts;
      h_quiet := quiet |>
End
Definition Machine_def:
 Machine stack fp code rest conts handlers exn heap next gval gfun sealed seal_user allocs =
   <| m_stack := stack;
      m_fp := fp;
      m_code := code;
      m_rest := rest;
      m_conts := conts;
      m_handlers := handlers;
      m_exn := exn;
      m_heap := heap;
      m_next := next;
      m_gval := gval;
      m_gfun := gfun;
      m_sealed := sealed;
      m_seal_user := seal_user;
      m_allocs := allocs |>
End
Definition Env_def:
 Env oom stack hash =
   <| e_oom := oom;
      e_stack := stack;
      e_hash := hash |>
End
Datatype:
 jreq = JOpen text stream_dir | JClose num | JRead num | JWrite num num
      | JTime bool | JReadFile text | JWrites num (num list)
End
Datatype:
 jres = JOpened num | JFailed | JDone | JByte num | JEof | JTimeIs num
      | JFile (num list) | JReadFailed
End
Datatype:
 stuck = RBadSlot num | RBadConst | RBadLabel | RFallOff | RBadCapture | RBadCode
       | RIdentity | RCyclic | RExcluded prim | RArgs
End
Datatype:
 final = FReturn jitval | FError jitval | FExit int
End
Datatype:
 move = MTau machine | MIO jreq (jres -> machine)
      | MFinal final machine | MStuck stuck
End

Definition skey_def:
 skey n = succ_pos (binary_of_num n)
End
Definition sread_def:
 sread m s = tget (skey (m.m_fp + s)) m.m_stack
End
Definition swrite_def:
 swrite m s v = tset (skey (m.m_fp + s)) v m.m_stack
End
Definition set_stack_def:
 set_stack m st = m with m_stack := st
End
Definition set_rest_def:
 set_rest m r = m with m_rest := r
End
Definition set_ctl_def:
 set_ctl m st fp c r ks =
   m with <| m_stack := st; m_fp := fp; m_code := c; m_rest := r; m_conts := ks |>
End
Definition set_handlers_def:
 set_handlers m hs = m with m_handlers := hs
End
Definition set_exn_def:
 set_exn m e = m with m_exn := e
End
Definition set_heap_def:
 set_heap m h = m with m_heap := h
End
Definition set_globals_def:
 set_globals m gv gf se su =
   m with <| m_gval := gv; m_gfun := gf; m_sealed := se; m_seal_user := su |>
End
Definition alloc_def:
 alloc m ob =
   let l = m.m_next in
   (l, m with <| m_heap := tset l ob m.m_heap; m_next := inc l;
                 m_allocs := m.m_allocs + 1 |>)
End
Definition vlist_def:
 (vlist VNil = SOME []) /\
 (vlist (VPair a d) = OPTION_MAP (CONS a) (vlist d)) /\
 (vlist _ = NONE)
End
Definition of_list_def:
 (of_list [] = VNil) /\
 (of_list (a::d) = VPair a (of_list d))
End

val _ = export_theory();
