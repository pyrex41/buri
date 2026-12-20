open HolKernel Parse boolLib bossLib arithmeticTheory listTheory bitTheory;
val _ = new_theory "buriRVSlots";

(* Structural acceptance conditions of read_slots, before base addition.
   Limits are the byte lengths from the pinned image header. *)
Definition ptr_tag_def:
 ptr_tag v <=> MEM (v MOD 8) [1;3;5;6]
End
Definition offset_ok_def:
 offset_ok base off <=>
    base < 4 /\ off < EL base [1073741823;287824;941472;112704] /\
    (ptr_tag off <=> base <> 0)
End
Definition wide_ok_def:
 wide_ok v <=>
   ~ptr_tag v \/
   offset_ok (if (v DIV 4611686018427387904) MOD 2 = 1 then 3 else if (v DIV 2305843009213693952) MOD 2 = 1 then 2 else 1)
     (v MOD 2305843009213693952 + (v DIV 9223372036854775808) * 9223372036854775808)
End
Datatype:
 phase = RangeStart | RangeCount num | Entry num | EscapeLow num | EscapeHigh num num
End
Datatype:
 scan = Bad | Done | Scan (num list) num phase
End
Definition advance_slot_def:
 advance_slot tables after n =
   Scan tables after (if n = 1 then RangeStart else Entry (n-1))
End
Definition read_unit_def:
 read_unit state x =
   if x >= 4294967296 then Bad else
   case state of
    Scan (limit::rest) prior ph =>
     (case ph of
       RangeStart => Scan (limit::rest) prior (RangeCount x)
     | RangeCount first =>
          if x = 0 then
            (if first <> 0 then Bad else if rest = [] then Done else Scan rest 0 RangeStart)
          else if first < prior \/ first + x > limit then Bad
          else Scan (limit::rest) (first+x) (Entry x)
     | Entry n =>
          if x = 1073741823 then Scan (limit::rest) prior (EscapeLow n)
          else if offset_ok (x DIV 1073741824) (x MOD 1073741824)
               then advance_slot (limit::rest) prior n else Bad
     | EscapeLow n => Scan (limit::rest) prior (EscapeHigh n x)
     | EscapeHigh n lo => if wide_ok (lo + 4294967296*x)
                         then advance_slot (limit::rest) prior n else Bad)
   | _ => Bad
End
val _ = export_theory ();
