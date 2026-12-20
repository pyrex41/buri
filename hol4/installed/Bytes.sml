Definition readLE021_def:
 (readLE021 0 (m:word64 -> word8 option) (a:word64) = SOME (0w:word64)) /\
 (readLE021 (SUC n) m a =
    case m a of
      NONE => NONE
    | SOME lo => OPTION_MAP (λhi. (hi << 8) || w2w lo) (readLE021 n m (a + 1w)))
End

Definition fetchBytes021_def:
 fetchBytes021 (m:word64 -> word8 option) (exec:word64 -> bool) (pc:word64) : word32 option =
   if word_bit 0 pc then NONE else
   let byte_at = (λa. if exec a then m a else NONE) in
   case readLE021 2 byte_at pc of
     NONE => NONE
   | SOME lo =>
       if lo && 3w <> 3w then SOME (w2w lo)
       else if lo && 31w = 31w then NONE
       else case readLE021 2 byte_at (pc + 2w) of
              NONE => NONE
            | SOME hi => SOME ((w2w hi << 16) || w2w lo)
End
