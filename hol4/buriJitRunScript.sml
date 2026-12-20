open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory sumTheory buriJitBytecodeTheory buriJitFloatTheory
     buriJitMachineTheory buriJitDisplayTheory buriJitLoaderTheory
     buriJitMemoryTheory buriJitPrimitivesTheory;
val _ = new_theory "buriJitRun";

(* JitBytecode.v, enter through start. *)
Definition enter_def:
 enter e m callee argc st fp ks =
 case callee of
   VClo l => (case tget l m.m_heap of
     SOME (OClo c _) =>
       let m' = set_ctl m st fp c (code_ins c) ks in
       let msg = λu:unit. case code_name c of
         VSym s => text_of_sym s ++ t ": expected " ++
           MAP binary_of_num (z_digits (&(code_arity c))) ++
           t (if code_arity c = 1 then " argument, got " else " arguments, got ") ++
           MAP binary_of_num (z_digits (&argc))
       | _ => t "wrong number of arguments" in
       let checked = λr. if e.e_stack (fp + code_frame c)
                         then raise_s m' "stack overflow" else MTau (set_rest m' r) in
       if argc = code_arity c then checked (code_ins c)
       else (case code_entry c of
         SOME (n,lb) => if argc = n then
           (case find_label lb (code_ins c) of SOME r => checked r | NONE => MStuck RBadLabel)
           else raise m' (msg ()) VCleared
       | NONE => raise m' (msg ()) VCleared)
   | _ => MStuck RBadCode)
 | _ => MStuck RBadCode
End

Definition callee_named_def:
 callee_named m f = case tget f m.m_gfun of
   SOME (VClo l) => INL (VClo l)
 | _ => INR (raise_v m "undefined function ~S" (VSym f))
End

Definition callee_value_def:
 callee_value m a = case sread m (a + 1) of
   SOME (VClo l) => INL (VClo l)
 | SOME VCleared => INR (raise_v m "undefined function ~S" VCleared)
 | NONE => INR (raise_v m "undefined function ~S" VCleared)
 | SOME v => INR (raise_v m "~S is not a function" v)
End

Definition do_call_def:
 do_call e m d a n r cv = case cv of
   INR mv => mv
 | INL callee =>
   let st = tset (skey (m.m_fp + a + 1)) callee m.m_stack in
   enter e m callee n st (m.m_fp + a) (Cont m.m_code r d a :: m.m_conts)
End

Definition move_args_def:
 (move_args st fp a 0 i = SOME st) /\
 (move_args st fp a (SUC n) i =
   case tget (skey (fp + a + 2 + i)) st of
     SOME v => move_args (tset (skey (fp + 2 + i)) v st) fp a n (i + 1)
   | NONE => NONE)
End

Definition do_tail_def:
 do_tail e m a n cv = case cv of
   INR mv => mv
 | INL callee =>
   case (if a = 0 then SOME m.m_stack else move_args m.m_stack m.m_fp a n 0) of
     SOME st => enter e m callee n (tset (skey (m.m_fp + 1)) callee st) m.m_fp m.m_conts
   | NONE => MStuck (RBadSlot a)
End

Definition read_op_def:
 read_op m opr = case opr of
   OSlot s => sread m s
 | OConst k => oEL k (code_consts m.m_code)
End

Definition do_return_def:
 do_return m v = case m.m_conts of
   [] => MFinal (FReturn v) m
 | k::ks =>
   let fp = m.m_fp - k.k_window in
   MTau (set_ctl m (tset (skey (fp + k.k_dst)) v m.m_stack) fp k.k_code k.k_rest ks)
End

Definition next_def:
 next e ptab initial = case initial.m_rest of
   [] => MStuck RFallOff
 | ins::r =>
   let m = set_rest initial r in
   let jump = λl. case find_label l (code_ins m.m_code) of
     SOME rest => MTau (set_rest m rest) | NONE => MStuck RBadLabel in
   case ins of
     IMove d s => (case sread m s of
       SOME v => MTau (set_stack m (swrite m d v)) | NONE => MStuck (RBadSlot s))
   | IConst d k => (case oEL k (code_consts m.m_code) of
       SOME v => MTau (set_stack m (swrite m d v)) | NONE => MStuck RBadConst)
   | ICapture d c => (case sread m 1 of
       SOME (VClo l) => (case tget l m.m_heap of
         SOME (OClo _ caps) => (case oEL c caps of
           SOME v => MTau (set_stack m (swrite m d v)) | NONE => MStuck RBadCapture)
       | _ => MStuck RBadCapture)
     | _ => MStuck RBadCapture)
   | IClosure d c ss =>
     (case (oEL c (code_codes m.m_code), all_some (MAP (sread m) ss)) of
       (SOME nc,SOME caps) =>
         if e.e_oom m.m_allocs then raise_s m "out of memory" else
         let (l,m') = alloc m (OClo nc caps) in MTau (set_stack m' (swrite m' d (VClo l)))
     | (NONE,_) => MStuck RBadCode
     | (_,NONE) => MStuck (RBadSlot d))
   | IPrim d p ops => (case all_some (MAP (read_op m) ops) of
       NONE => MStuck (RBadSlot d)
     | SOME args => if allocates p /\ e.e_oom m.m_allocs then raise_s m "out of memory"
                    else prim_step e ptab m d p args)
   | ILabel _ => MTau m
   | IInline _ _ => MTau m
   | IEntry _ _ => MTau m
   | IJump l => jump l
   | IJumpIfFalse opr l => (case read_op m opr of
       SOME (VBool T) => MTau m
     | SOME (VBool F) => jump l
     | SOME v => raise_v m "~S is not a boolean" v
     | NONE => MStuck (RBadSlot 0))
   | ICall d a f n => do_call e m d a n r (callee_named m f)
   | ICallSealed d a f n => do_call e m d a n r (callee_named m f)
   | ICallValue d a n => do_call e m d a n r (callee_value m a)
   | ITail a f n => do_tail e m a n (callee_named m f)
   | ITailSealed a f n => do_tail e m a n (callee_named m f)
   | ITailValue a n => do_tail e m a n (callee_value m a)
   | IReturn opr => (case read_op m opr of
       SOME v => do_return m v | NONE => MStuck (RBadSlot 0))
   | IPushHandler l => (case find_label l (code_ins m.m_code) of
       NONE => MStuck RBadLabel
     | SOME rest =>
       let quiet = case rest of IException _ :: _ => F | _ => T in
       MTau (set_handlers m (Handler m.m_code l m.m_fp m.m_conts quiet :: m.m_handlers)))
   | IPopHandler => (case m.m_handlers of
       _::hs => MTau (set_handlers m hs) | [] => MStuck RBadCode)
   | IException d => MTau (set_stack m (swrite m d m.m_exn))
   | IJumpUnlessEntry s n l => (case sread m s of
       SOME (VClo c) => (case tget c m.m_heap of
         SOME (OClo cd _) => (case code_entry cd of
           SOME (x,_) => if x = n then MTau m else jump l
         | NONE => jump l)
       | _ => jump l)
     | SOME _ => jump l
     | NONE => MStuck (RBadSlot s))
End

Definition boot_code_def:
 boot_code = Code VNil 0 NONE 2 [] [IReturn (OConst 0)] [] VNil
End
Definition empty_machine_def:
 empty_machine = Machine Leaf 0 boot_code [] [] [] VNil Leaf XH Leaf Leaf Leaf F 0
End
Datatype:
 result = RDone final machine | RStuck stuck | RNeedsIO | ROutOfFuel
End

Definition run_def:
 (run e ptab 0 m = ROutOfFuel) /\
 (run e ptab (SUC f) m = case next e ptab m of
   MTau m' => run e ptab f m'
 | MIO _ _ => RNeedsIO
 | MFinal out m' => RDone out m'
 | MStuck w => RStuck w)
End

Definition start_def:
 start e m callee = enter e (set_handlers m []) callee 0 (tset (skey 1) callee Leaf) 0 []
End

val _ = export_theory();
