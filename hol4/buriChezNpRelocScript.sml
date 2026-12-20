open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory
     integerTheory int_bitwiseTheory stringTheory buriChezNpReaderTheory buriChezNpCoreTheory;
val _ = new_theory "buriChezNpReloc";

Definition digits_Z_acc_def:
 (digits_Z_acc (acc:int) [] = acc) /\
 (digits_Z_acc acc (c::r) = digits_Z_acc (acc * 10 + &(ORD c - 48)) r)
End
Definition z_of_atom_def:
 z_of_atom x = case x of
   Atom (c::r) =>
     (if is c 45 then
        if r <> "" /\ all_digits r then SOME (~(digits_Z_acc 0 r)) else NONE
      else if all_digits (c::r) then SOME (digits_Z_acc 0 (c::r)) else NONE)
 | _ => NONE
End
Definition le_bytes_def:
 le_bytes n (v:int) = GENLIST (\j. int_and (v / (2 ** (8*j))) 255) n
End
Datatype:
 reloc_kind = RAbs | RCall | RJump
End
Datatype:
 reloc = mkReloc reloc_kind num int sexp
End
Definition r_kind_def:
 r_kind (mkReloc k p d t) = k
End
Definition r_offset_def:
 r_offset (mkReloc k p d t) = p
End
Definition r_disp_def:
 r_disp (mkReloc k p d t) = d
End
Definition r_target_def:
 r_target (mkReloc k p d t) = t
End
Definition code_data_disp_def:
 code_data_disp = (65:int)
End
Definition head_is_def:
 head_is x k = case x of
   Lst (Atom a::_) => a = k
 | Dot [Atom a] _ => a = k
 | _ => F
End

Definition layout_def:
 (layout (pos:num) [] = SOME ([],[])) /\
 (layout pos (e::r) =
   case e of
     Dot [Atom k] v =>
       (case z_of_atom v of
          NONE => NONE
        | SOME n =>
           if k = "long" /\ 0 <= n /\ n < 2 ** 32 then
             OPTION_MAP (\(bs,rs). (le_bytes 4 n ++ bs,rs)) (layout (pos+4) r)
           else if k = "quad" /\ 0 <= n /\ n < 2 ** 64 then
             OPTION_MAP (\(bs,rs). (le_bytes 8 n ++ bs,rs)) (layout (pos+8) r)
           else NONE)
   | Lst [Atom k] =>
       (if k = "code-top-link" then
          OPTION_MAP (\(bs,rs). (le_bytes 8 (code_data_disp + &pos) ++ bs,rs))
                     (layout (pos+8) r)
        else NONE)
   | Lst [Atom k;n;target] =>
       (let mk = \kind width.
          case z_of_atom n of
            NONE => NONE
          | SOME d => if width <= pos then
              OPTION_MAP (\(bs,rs). (bs,mkReloc kind (pos-width) d target::rs)) (layout pos r)
            else NONE
        in if k = "arm64-abs" then mk RAbs 16
           else if k = "arm64-call" then mk RCall 20
           else if k = "arm64-jump" then mk RJump 20 else NONE)
   | _ => NONE)
End

Definition movz_opcode_def:
 movz_opcode = (3531603968:int)
End
Definition movk_opcode_def:
 movk_opcode = (4068474880:int)
End
Definition address_bits_mask_def:
 address_bits_mask = (2097120:int)
End
Definition set_abs_word_def:
 set_abs_word (k:num) dest (item:int) =
   int_or (int_or (int_or (if k = 0 then movz_opcode else movk_opcode)
                          (&k * 2 ** 21)) dest)
          (int_and (item / (2 ** (16*k))) 65535 * 2 ** 5)
End
Definition set_abs_bytes_def:
 set_abs_bytes dest item = FLAT (GENLIST (\k. le_bytes 4 (set_abs_word k dest item)) 4)
End
Definition word_at_def:
 word_at (bs:int list) off =
   FOLDR (\j acc. int_or acc
      ((if off+j < LENGTH bs then EL (off+j) bs else 0) * 2 ** (8*j))) 0 [0;1;2;3]
End
Definition get_abs_def:
 get_abs bs off =
   FOLDR (\k acc. int_or acc
      ((int_and (word_at bs (off+4*k)) address_bits_mask / (2 ** 5)) * 2 ** (16*k)))
      0 [0;1;2;3]
End
Definition dest_reg_def:
 dest_reg bs off = int_and (word_at bs (off+12)) 31
End
Definition overwrite_def:
 (overwrite ([]:int list) off ns = []) /\
 (overwrite (b::r) 0 [] = b::r) /\
 (overwrite (b::r) 0 (n::nr) = n::overwrite r 0 nr) /\
 (overwrite (b::r) (SUC i) ns = b::overwrite r i ns)
End
Definition instantiate_def:
 (instantiate tmpl [] items = tmpl) /\
 (instantiate tmpl (r::rr) [] = tmpl) /\
 (instantiate tmpl (r::rr) (i::ir) =
   instantiate (overwrite tmpl (r_offset r) (set_abs_bytes (dest_reg tmpl (r_offset r)) i)) rr ir)
End
Definition items_of_def:
 items_of captured rs = MAP (\r. get_abs captured (r_offset r)) rs
End
Definition window_def:
 window (bs:int list) off = TAKE 16 (DROP off bs)
End
Definition zlist_eqb_def:
 zlist_eqb (a:int list) b = (a = b)
End
Definition template_windows_zero_def:
 template_windows_zero tmpl rs =
   EVERY (\r. zlist_eqb (window tmpl (r_offset r))
                        (set_abs_bytes (dest_reg tmpl (r_offset r)) 0)) rs
End
Definition windows_disjoint_def:
 (windows_disjoint [] = T) /\
 (windows_disjoint (r::rest) =
   (EVERY (\s. r_offset r + 16 <= r_offset s \/ r_offset s + 16 <= r_offset r) rest /\
    windows_disjoint rest))
End

Definition relocs_of_lines_def:
 (relocs_of_lines [] = SOME []) /\
 (relocs_of_lines (l::r) =
   if l = "" then relocs_of_lines r else
   case read_exactly l of
     SOME (Dot [Atom name] (Atom off)) =>
       (if all_digits off then OPTION_MAP (CONS (name,digits_nat off)) (relocs_of_lines r)
        else NONE)
   | _ => NONE)
End
Definition target_code_name_def:
 target_code_name t = case t of
   Lst [Atom k; Vec (Atom l::Atom name::_)] =>
     (if k = "library-code" /\ l = "libspec" then SOME ("#<code " ++ name ++ ">")
      else NONE)
 | _ => NONE
End
Definition table_of_def:
 (table_of [] = SOME []) /\
 (table_of (r::rr) =
   case (target_code_name (r_target r), table_of rr) of
     (SOME n,SOME t) => SOME ((n,r_offset r)::t)
   | _ => NONE)
End
Definition pair_eqb_def:
 pair_eqb (a:string # num) b = (FST a = FST b /\ SND a = SND b)
End
Definition same_table_def:
 same_table a b =
   (LENGTH a = LENGTH b /\ EVERY (\x. EXISTS (pair_eqb x) b) a /\
    EVERY (\x. EXISTS (pair_eqb x) a) b)
End
Definition hex_val_def:
 hex_val c =
   let n = ORD c in
   if 48 <= n /\ n <= 57 then SOME (&(n-48):int)
   else if 65 <= n /\ n <= 70 then SOME (&(n-55))
   else if 97 <= n /\ n <= 102 then SOME (&(n-87))
   else NONE
End
Definition hex_Z_acc_def:
 (hex_Z_acc acc [] = SOME acc) /\
 (hex_Z_acc acc (c::r) =
   case hex_val c of SOME v => hex_Z_acc (acc * 16 + v) r | NONE => NONE)
End
Definition words_of_lines_def:
 (words_of_lines expect [] = SOME []) /\
 (words_of_lines expect (l::r) =
   if l = "" \/ TAKE 1 l = "#" then words_of_lines expect r
   else if LENGTH l = 13 then
     case (hex_Z_acc 0 (TAKE 4 l), hex_Z_acc 0 (TAKE 8 (DROP 5 l))) of
       (SOME off,SOME w) =>
         (if off = expect then OPTION_MAP (CONS w) (words_of_lines (expect+4) r) else NONE)
     | _ => NONE
   else NONE)
End
Definition bytes_of_hex_def:
 bytes_of_hex text =
   OPTION_MAP (\ws. FLAT (MAP (le_bytes 4) ws)) (words_of_lines 0 (split_lines text))
End

Definition find_code_def:
 (find_code 0 name x = NONE) /\
 (find_code (SUC f) name x =
   let first = \xs. FOLDR (\y rest. case find_code f name y of
                                      SOME v => SOME v | NONE => rest) NONE xs in
   case x of
     Lst (Atom k::_::_::_::Str n::_::sz::Lst entries::_) =>
       (if k = "code" /\ n = name then OPTION_MAP (\s. (s,entries)) (z_of_atom sz)
        else first (Atom k::entries))
   | Lst xs => first xs
   | Vec xs => first xs
   | Rec xs => first xs
   | Dot xs t => first (t::xs)
   | Def _ y => find_code f name y
   | _ => NONE)
End
Definition check_code_object_def:
 check_code_object tmpl rs sz captured table =
   (&(LENGTH tmpl) = (sz:int) /\
    LENGTH captured = LENGTH tmpl /\
    windows_disjoint rs /\
    EVERY (\r. r_offset r + 16 <= LENGTH tmpl) rs /\
    template_windows_zero tmpl rs /\
    zlist_eqb (instantiate tmpl rs (items_of captured rs)) captured /\
    (case table_of rs of SOME t => same_table t table | NONE => F))
End

val goals = [
 ("check_code_object_sound", ``!tmpl rs sz captured table.
   check_code_object tmpl rs sz captured table ==>
   captured = instantiate tmpl rs (items_of captured rs) /\
   template_windows_zero tmpl rs /\
   &(LENGTH tmpl) = sz /\
   (?t. table_of rs = SOME t /\ same_table t table)``)
];
val _ = List.app (fn (id,tm) =>
 if type_of tm = bool andalso null (free_vars tm) andalso null (type_vars_in_term tm)
 then print ("BURI_GOAL ChezNpReloc." ^ id ^ " UNKNOWN\n")
 else raise Fail id) goals;
val _ = buriTerm.emit "ChezNpReloc." goals;
val _ = export_theory();
