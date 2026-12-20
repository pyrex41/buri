open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriJitBytecodeTheory buriJitMachineTheory buriJitDisplayTheory;
val _ = new_theory "buriJitLoader";

(* rocq/JitBytecode.v, loader. Machine indices are naturals. *)
Datatype:
 loaded = LOk 'a | LErr string
End
Definition small_int_def:
 small_int v bound = case v of
   VFix z => if 0 <= z /\ z < bound then SOME (Num z) else NONE
 | _ => NONE
End
Definition lim_def:
 lim n = (&n:int)
End
Definition operand_of_def:
 operand_of v frame nconst = case v of
   VPair (VSym c) (VPair k VNil) =>
     if c = S_const then OPTION_MAP OConst (small_int k (lim nconst)) else NONE
 | VPair _ _ => NONE
 | _ => OPTION_MAP OSlot (small_int v (lim frame))
End
Definition all_some_def:
 (all_some [] = SOME []) /\
 (all_some (NONE::xs) = NONE) /\
 (all_some (SOME x::xs) = OPTION_MAP (CONS x) (all_some xs))
End
Definition prim_lookup_def:
 (prim_lookup s [] = (NONE:(prim # num) option)) /\
 (prim_lookup s ((n,p,a)::xs) =
   if sym n = s then SOME (p,a) else prim_lookup s xs)
End
Definition b2_def:
 b2 = (4294967295:int)
End
Definition sn_def:
 sn v f = small_int v (lim f)
End
Definition window_ok_def:
 window_ok a count (frame:num) = (a + 1 + count < frame)
End

Definition encode_def:
 encode ptab insn frame nconst ncode =
 case vlist insn of
   NONE => LErr "malformed instruction"
 | SOME [] => LErr "malformed instruction"
 | SOME (VSym opcode :: args) =>

   let bad = LErr "bad operand" in
   let cnt = LErr "wrong operand count" in
   let win = LErr "call window outside the frame" in
   let iss = (\s. opcode = sym s) in
   if iss "move" then (case args of
     [d; s] => (case (sn d frame, sn s frame) of (SOME d, SOME s) => LOk (IMove d s) | (_, _) => bad )
     | _ => cnt )
   else if iss "const" then (case args of
     [d; k] => (case (sn d frame, sn k nconst) of (SOME d, SOME k) => LOk (IConst d k) | (_, _) => bad )
     | _ => cnt )
   else if iss "capture" then (case args of
     [d; i] => (case (sn d frame, small_int i 256) of (SOME d, SOME i) => LOk (ICapture d i) | (_, _) => bad )
     | _ => cnt )
   else if iss "closure" then (case args of
     d :: c :: ss => (case (sn d frame, sn c ncode, all_some (MAP (\s. sn s frame) ss)) of (SOME d, SOME c, SOME ss) => LOk (IClosure d c ss) | (_, _, _) => bad )
     | _ => cnt )
   else if iss "prim" then (case args of
     d :: VSym p :: os =>
       (case (sn d frame) of NONE => bad | SOME d =>
       (case (tget p ptab) of  SOME (pr, a) =>
         if a = LENGTH os then
           (case (all_some (MAP (\arg. operand_of arg frame nconst) os)) of  SOME os => LOk (IPrim d pr os) | NONE => bad )
         else LErr "unknown primitive or wrong arity"
       | NONE => LErr "unknown primitive or wrong arity" ) )
     | _ :: _ :: _ => LErr "unknown primitive or wrong arity"
     | _ => cnt )
   else if iss "label" then (case args of
     [l] => (case (small_int l b2) of SOME l => LOk (ILabel l) | NONE => bad ) | _ => cnt )
   else if iss "jump" then (case args of
     [l] => (case (small_int l b2) of SOME l => LOk (IJump l) | NONE => bad ) | _ => cnt )
   else if iss "jump-if-false" then (case args of
     [arg; l] => (case (operand_of arg frame nconst, small_int l b2) of (SOME arg, SOME l) => LOk (IJumpIfFalse arg l) | (_, _) => bad )
     | _ => cnt )
   else if (iss "call") \/ (iss "call-sealed") then (case args of
     [d; a; VSym f; n] => (case (sn d frame, sn a frame, small_int n 256) of (SOME d, SOME a, SOME n) =>
         if window_ok a n frame then LOk (if iss "call" then ICall d a f n else ICallSealed d a f n) else win
       | (_, _, _) => bad )
     | [_; _; _; _] => bad
     | _ => cnt )
   else if iss "call-value" then (case args of
     [d; a; n] => (case (sn d frame, sn a frame, small_int n 256) of (SOME d, SOME a, SOME n) => if window_ok a n frame then LOk (ICallValue d a n) else win
       | (_, _, _) => bad )
     | _ => cnt )
   else if (iss "tail-call") \/ (iss "tail-call-sealed") then (case args of
     [a; VSym f; n] => (case (sn a frame, small_int n 256) of (SOME a, SOME n) =>
         if window_ok a n frame then LOk (if iss "tail-call" then ITail a f n else ITailSealed a f n) else win
       | (_, _) => bad )
     | [_; _; _] => bad
     | _ => cnt )
   else if iss "tail-call-value" then (case args of
     [a; n] => (case (sn a frame, small_int n 256) of (SOME a, SOME n) => if window_ok a n frame then LOk (ITailValue a n) else win
       | (_, _) => bad )
     | _ => cnt )
   else if iss "return" then (case args of
     [arg] => (case (operand_of arg frame nconst) of SOME arg => LOk (IReturn arg) | NONE => bad ) | _ => cnt )
   else if iss "push-handler" then (case args of
     [l] => (case (small_int l b2) of SOME l => LOk (IPushHandler l) | NONE => bad ) | _ => cnt )
   else if iss "pop-handler" then (case (args) of [] => LOk IPopHandler | _ => cnt )
   else if iss "exception" then (case args of
     [d] => (case (sn d frame) of SOME d => LOk (IException d) | NONE => bad ) | _ => cnt )
   else if iss "entry" then (case args of
     [n; l] => (case (small_int n 256, small_int l b2) of (SOME n, SOME l) => LOk (IEntry n l) | (_, _) => bad )
     | _ => cnt )
   else if iss "jump-unless-entry" then (case args of
     [s; n; l] => (case (sn s frame, small_int n 256, small_int l b2) of (SOME s, SOME n, SOME l) => LOk (IJumpUnlessEntry s n l) | (_, _, _) => bad )
     | _ => cnt )
   else if iss "inline" then (case args of
     [VSym f; n] => (case (small_int n b2) of SOME n => LOk (IInline f n) | NONE => bad )
     | [_; _] => bad
     | _ => cnt )
   else LErr "unknown instruction"
 | SOME _ => LErr "unknown instruction"
End

(* The instructions of code written by hand (real and word registers, loops): outside the named
   build. A gate compares this list with ops.h. The lowerer does not emit them, and the model refuses
   them when loading, where the real loader accepts them. *)
Definition excluded_ops_def:
 excluded_ops =
 ["loop";"again";"real-number";"real-box";"real-move";"real-neg";"real-abs";"real-sqrt";"real+";"real-";"real*";"real/"
 ;"real-unless<";"real-unless>";"real-unless<=";"real-unless>=";"real-unless=";"real-load";"real-store"
 ;"real-load-at";"real-store-at";"real-from-word";"word-from-real";"word-number";"word-box";"word-move"
 ;"word+";"word-";"word*";"word-and";"word-or";"word-xor";"word-shl";"word-shr";"word-sar";"word-rotl";"word-rotr"
 ;"word-unless<";"word-unless>";"word-unless<=";"word-unless>=";"word-unless=";"word-unless-u<";"word-unless-u>"
 ;"word-unless-u<=";"word-unless-u>=";"word-load8";"word-load16";"word-load32";"word-load-s32";"word-load64"
 ;"word-store8";"word-store16";"word-store32";"word-store64"]
End

Definition target_of_def:
 target_of i = case i of
   IJump l => SOME l | IPushHandler l => SOME l | IJumpIfFalse _ l => SOME l
 | IEntry _ l => SOME l | IJumpUnlessEntry _ _ l => SOME l | _ => NONE
End
Definition labels_of_def:
 (labels_of [] = []) /\
 (labels_of (i::xs) =
    case i of ILabel l => l::labels_of xs | _ => labels_of xs)
End
Definition nodup_N_def:
 nodup_N (xs:num list) = ALL_DISTINCT xs
End
Definition is_entry_def:
 is_entry i = case i of IEntry _ _ => T | _ => F
End
Definition is_transfer_def:
 is_transfer i = case i of
   IReturn _ => T | IJump _ => T | ITail _ _ _ => T
 | ITailSealed _ _ _ => T | ITailValue _ _ => T | _ => F
End
Definition check_control_def:
 check_control iss = case iss of [] => F | first::rest =>
   let ls = labels_of iss in
   nodup_N ls /\
   EVERY (\i. case target_of i of SOME l => MEM l ls | NONE => T) iss /\
   ~EXISTS is_entry rest /\ is_transfer (LAST iss)
End
Definition map_loaded_def:
 (map_loaded f [] = LOk []) /\
 (map_loaded f (x::xs) =
   case f x of
     LErr e => LErr e
   | LOk y => (case map_loaded f xs of LErr e => LErr e | LOk ys => LOk (y::ys)))
End

Definition build_code_def:
 (build_code ptab 0 = (\form. LErr "malformed code object")) /\
 (build_code ptab (SUC fuel) = (\form.
   let bad = LErr "malformed code object" in
   case vlist form of
     SOME (VSym h::name::arity::frame::consts::insns::codes::more) =>
       if h <> S_code \/ LENGTH more > 1 then bad else
       (case small_int arity 256, small_int frame 1048576,
             vlist consts, vlist insns, vlist codes of
          SOME ar, SOME fr, SOME cs, SOME iss, SOME ns =>
            if fr < ar + 2 then bad else
            let inline_val = (case more of [x] => x | _ => VNil) in
            (case map_loaded (build_code ptab fuel) ns of
               LErr e => LErr e
             | LOk nested =>
               (case map_loaded (\i. encode ptab i fr (LENGTH cs) (LENGTH ns)) iss of
                  LErr e => LErr e
                | LOk ins =>
                  if ~check_control ins then
                    LErr "bad control flow: labels or the final instruction"
                  else case ins of
                    IEntry n l :: _ =>
                      if n <= ar \/ fr < n + 2 then
                        LErr "entry outside the frame or not above the arity"
                      else LOk (Code name ar (SOME (n,l)) fr cs ins nested inline_val)
                  | _ => LOk (Code name ar NONE fr cs ins nested inline_val)))
        | _ => bad)
   | _ => bad))
End
Definition prim_tree_def:
 prim_tree = FOLDL (\tr (n,p,a). tset (sym n) (p,a) tr) Leaf prim_table
End

Definition install_def:
 install ptab m d form =
   let build = (\c. case build_code ptab 64 c of
       LErr e => LErr e | LOk co => LOk (alloc m (OClo co []))) in
   let bad = raise_s m "install: expected (defun Name Code) or a code object" in
   case vlist form of
     SOME [VSym h; VSym name; c] =>
       if h <> S_defun then bad else
       (case tget name m.m_sealed of
          SOME _ => raise_v m "~S is sealed and cannot be redefined" (VSym name)
        | NONE =>
          (case build c of
             LErr e => raise_s m e
           | LOk (l,m1) =>
             let se = if m1.m_seal_user then tset name () m1.m_sealed else m1.m_sealed in
             let m2 = set_globals m1 m1.m_gval (tset name (VClo l) m1.m_gfun)
                                  se m1.m_seal_user in
             ret_to m2 d (VSym name)))
   | _ => (case form of
             VPair (VSym h) _ =>
               if h <> S_code then bad else
               (case build form of
                  LErr e => raise_s m e
                | LOk (l,m1) => ret_to m1 d (VClo l))
           | _ => bad)
End

val _ = export_theory ();
