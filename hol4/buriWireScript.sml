open HolKernel Parse boolLib bossLib arithmeticTheory listTheory optionTheory;
val _ = new_theory "buriWire";

(* Eight explicit Boolean fields preserve the source Ascii payload without
   relying on host strings or a character encoding convention. *)
Datatype:
  char8 = C8 bool bool bool bool bool bool bool bool
End
Datatype:
  wstr = WNil | WCons char8 wstr
End
Datatype:
  datum = DNil | Atom bool wstr | Cons datum datum
End

Definition char_bits_def:
  char_bits (C8 a b c d e f g h) = [a;b;c;d;e;f;g;h]
End
Definition wlength_def:
  (wlength WNil = 0) /\  (wlength (WCons c rest) = SUC (wlength rest))
End
Definition string_bits_def:
  (string_bits WNil = [F]) /\  (string_bits (WCons c rest) =
    T :: (char_bits c ++ string_bits rest))
End
Definition encode_def:
  (encode DNil = [F;F]) /\  (encode (Atom tag s) = F :: T :: tag :: string_bits s) /\  (encode (Cons a b) = T :: (encode a ++ encode b))
End
Definition read_string_def:
  (read_string 0 bs = NONE) /\  (read_string (SUC n) bs =
    case bs of
      F::rest => SOME (WNil,rest)
    | T::a::b::c::d::e::f::g::h::rest =>
        (case read_string n rest of
           SOME (s,tail) => SOME (WCons (C8 a b c d e f g h) s,tail)
         | NONE => NONE)
    | _ => NONE)
End
Definition read_def:
  (read 0 bs = NONE) /\  (read (SUC n) bs =
    case bs of
      F::F::rest => SOME (DNil,rest)
    | F::T::tag::rest =>
        (case read_string (SUC (LENGTH rest)) rest of
           SOME (s,tail) => SOME (Atom tag s,tail)
         | NONE => NONE)
    | T::rest =>
        (case read n rest of
           SOME (a,mid) =>
             (case read n mid of
                SOME (b,tail) => SOME (Cons a b,tail)
              | NONE => NONE)
         | NONE => NONE)
    | _ => NONE)
End
Definition height_def:
  (height (Cons a b) = SUC (MAX (height a) (height b))) /\  (height _ = 1)
End
Definition decode_def:
  decode bs = case read (SUC (LENGTH bs)) bs of
    SOME (d,[]) => SOME d | _ => NONE
End
Definition bit_text_def:
  (bit_text [] = WNil) /\
  (bit_text (b::rest) =
    WCons (if b then C8 T F F F T T F F else C8 F F F F T T F F)
          (bit_text rest))
End
Definition text_bits_def:
  (text_bits WNil = SOME []) /\
  (text_bits (WCons (C8 F F F F T T F F) rest) =
    case text_bits rest of SOME bs => SOME (F::bs) | NONE => NONE) /\
  (text_bits (WCons (C8 T F F F T T F F) rest) =
    case text_bits rest of SOME bs => SOME (T::bs) | NONE => NONE) /\
  (text_bits (WCons c rest) = NONE)
End
Definition capture_def:
  capture d = bit_text (encode d)
End
Definition decode_text_def:
  decode_text s = case text_bits s of SOME bs => decode bs | NONE => NONE
End

val goals = [
 ("string_bits_length",
  ``!s. LENGTH (string_bits s) = 1 + 9 * wlength s``),
 ("read_string_complete",
  ``!s n tail. wlength s < n ==>
      read_string n (string_bits s ++ tail) = SOME (s,tail)``),
 ("read_string_sound",
  ``!n bs s tail. read_string n bs = SOME (s,tail) ==>
      bs = string_bits s ++ tail``),
 ("read_complete",
  ``!d n tail. height d <= n ==>
      read n (encode d ++ tail) = SOME (d,tail)``),
 ("read_sound",
  ``!n bs d tail. read n bs = SOME (d,tail) ==>
      bs = encode d ++ tail``),
 ("height_fits",
  ``!d. height d <= LENGTH (encode d)``),
 ("decode_encode",
  ``!d. decode (encode d) = SOME d``),
 ("decode_exact",
  ``!bs d. decode bs = SOME d ==> encode d = bs``),
 ("encode_injective",
  ``!a b. encode a = encode b ==> a = b``),
 ("text_roundtrip",
  ``!bs. text_bits (bit_text bs) = SOME bs``),
 ("text_exact",
  ``!s bs. text_bits s = SOME bs ==> bit_text bs = s``),
 ("capture_roundtrip",
  ``!d. decode_text (capture d) = SOME d``),
 ("capture_exact",
  ``!s d. decode_text s = SOME d ==> capture d = s``)
]
val _ = List.app (fn (id,tm) =>
  if type_of tm = bool andalso null (free_vars tm) andalso
     null (type_vars_in_term tm)
  then print ("BURI_GOAL Wire.Wire." ^ id ^ " UNKNOWN\n")
  else raise Fail id) goals
val _ = buriTerm.emit "Wire.Wire." goals;
val _ = export_theory();
