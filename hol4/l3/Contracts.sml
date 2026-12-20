Definition l3Matches021_def:
 l3Matches021 (pc:word64) (ins:word32) <=>
   if rv_field ins 0 12 = 111 then
     case jalZero021 pc ins of NONE => F
     | SOME dest => jalL3021 pc (Decode ins) dest
   else
     case rv_decode ins of NONE => F
     | SOME (len,opn) =>
       if ins && 3w = 3w then
         len = 4w /\ projectL3021 (Decode ins) = SOME opn
       else len = 2w /\ w2n ins < 65536 /\
            projectL3021 (DecodeRVC (w2w ins)) = SOME opn
End

Definition l3Walk021_def:
 (l3Walk021 0 m ex pc stop <=> (pc:word64) = stop) /\
 (l3Walk021 (SUC n) m ex pc stop <=>
    case fetchBytes021 m ex pc of NONE => F
    | SOME ins => l3Matches021 pc ins /\
       l3Walk021 n m ex (pc + if ins && 3w = 3w then 4w else 2w) stop)
End

val goals = [
 ("decode_blocks", “!sub m ex. fullBlock021 sub m ex ==>
    l3Walk021 19 m ex (entry_pc021 sub) (entry_pc021 sub + 62w)”)
];
