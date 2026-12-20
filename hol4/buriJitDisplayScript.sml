open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     stringTheory integerTheory buriJitBytecodeTheory buriJitMachineTheory
     buriJitFloatTheory;
val _ = new_theory "buriJitDisplay";

(* rocq/JitBytecode.v 450-542. Float formatting uses num bytes. *)
Definition fmt_real_def:
 fmt_real b = MAP binary_of_num (format_real b)
End
Definition to_string_atom_def:
 to_string_atom v = case v of
   VFix z => MAP binary_of_num (z_text z)
 | VBool b => if b then t "true" else t "false"
 | VNil => t "()"
 | VPvar z => t "Var" ++ MAP binary_of_num (z_digits z)
 | VSym s => text_of_sym s
 | VStr s => [binary_of_num 34] ++ s ++ [binary_of_num 34]
 | VReal b => fmt_real b
 | VPair _ _ => t "#<pair>"
 | VClo _ => t "#<procedure>"
 | VVec _ => t "#<absvector>"
 | VStream _ => t "#<stream>"
 | VBytes _ => t "#<bytes>"
 | VExn _ => t "#<exception>"
 | VCleared => t "#<value>"
End
Definition sep_join_def:
 (sep_join [] = []) /\
 (sep_join (x::r) = x ++ FLAT (MAP (\i. t " " ++ i) r))
End
Definition is_fail_def:
 is_fail v = case v of VSym s => s = S_shen_fail_ | _ => F
End
Definition show_vec_def:
 show_vec sh cells =
   let raw = t "<<" ++ TAKE 61 (sep_join
               (MAP (\c. TAKE 61 (sh c)) (TAKE 61 cells))) ++ t ">>" in
   case cells of
     VFix z::rest =>
       if 0 <= z /\ z < int_of_num (LENGTH cells) then
         t "<" ++ TAKE 61 (sep_join
           (MAP (\c. if is_fail c then t "..." else TAKE 61 (sh c))
                (TAKE 61 (TAKE (Num z) rest)))) ++ t ">"
       else raw
   | _ => raw
End
Definition show_tail_def:
 (show_tail sh 0 x = []) /\
 (show_tail sh (SUC fl) x = case x of
    VPair a d => t " " ++ sh a ++ show_tail sh fl d
  | VNil => []
  | _ => t " | " ++ sh x)
End
Definition show_step_def:
 show_step h sh v = case v of
   VPair a d => t "[" ++ sh a ++ show_tail sh 64 d ++ t "]"
 | VVec l => (case tget l h of
     SOME (OVec [VSym s; a; b]) =>
       if text_of_sym s = t "shen.tuple" then
         t "(@p " ++ sh a ++ t " " ++ sh b ++ t ")"
       else show_vec sh [VSym s; a; b]
   | SOME (OVec cells) => show_vec sh cells
   | _ => t "#<value>")
 | VNil => t "[]"
 | _ => to_string_atom v
End
Definition show_def:
 (show h 0 = (\v:jitval. []:text)) /\
 (show h (SUC f) = show_step h (show h f))
End
Definition show_cut_def:
 show_cut h v = let s = show h 64 v in
   if LENGTH s <= 60 then s else TAKE 60 s ++ t "..."
End
Definition subst_tilde_def:
 (subst_tilde [] rep = NONE) /\
 (subst_tilde (c::r) rep =
   if c = binary_of_num 126 /\ r <> [] /\ HD r = binary_of_num 83
   then SOME (rep ++ TL r)
   else OPTION_MAP (CONS c) (subst_tilde r rep))
End
Definition exception_text_def:
 exception_text h msg v = case v of
   VCleared => msg
 | _ => let s = show_cut h v in
        case subst_tilde msg s of SOME r => r | NONE => msg ++ t " " ++ s
End

Definition find_label_def:
 (find_label l [] = NONE) /\
 (find_label l (i::r) = case i of
    ILabel x => if x = l then SOME r else find_label l r
  | _ => find_label l r)
End
Definition raise_def:
 raise m msg v = case m.m_handlers of
   [] => let (l,m') = alloc m (OExn msg v) in MFinal (FError (VExn l)) m'
 | h::hs => case find_label h.h_label (code_ins h.h_code) of
     NONE => MStuck RBadLabel
   | SOME r =>
       if h.h_quiet then
         MTau (set_exn (set_ctl (set_handlers m hs) m.m_stack h.h_fp
                         h.h_code r h.h_conts) VNil)
       else let (l,m') = alloc m (OExn msg v) in
         MTau (set_exn (set_ctl (set_handlers m' hs) m'.m_stack h.h_fp
                         h.h_code r h.h_conts) (VExn l))
End
Definition raise_s_def:
 raise_s m s = raise m (t s) VCleared
End
Definition raise_v_def:
 raise_v m s v = raise m (t s) v
End
Definition ret_to_def:
 ret_to m d v = MTau (set_stack m (swrite m d v))
End
Definition boolean_def:
 boolean m d b = ret_to m d (VBool b)
End

val _ = export_theory ();
