(* Pure, stable byte memory with a separate executable-byte predicate.
   The data and instruction views use the same addresses and contents.
   The two sparse images include only the observed instructions. *)
Definition installed021_def:
 installed021 sub m ex <=>
   EVERY (λ(a,b). m a = SOME b /\ ex a)
     (if sub then bytesSub021 else bytesAdd021)
End

Definition byteRun021_def:
 (byteRun021 0 m ex pc regs = SOME (pc,regs)) /\
 (byteRun021 (SUC n) m ex pc regs =
   case fetchBytes021 m ex pc of NONE => NONE
   | SOME ins =>
       case rv_step (readLE021 8 m) ins pc regs of NONE => NONE
       | SOME (dest,post) => byteRun021 n m ex dest post)
End

Definition byteFunction021_def:
 byteFunction021 sub m ex regs y ret <=>
   let start = entry_pc021 sub; x = regs 18; z = value021 sub x y in
   let miss = (x && 3w <> 0w \/ y && 3w <> 0w) in
   let count = if miss then 7 else if fit021 z then 18 else 14 in
   case byteRun021 count m ex start regs of
     NONE => F
   | SOME (pc,post) =>
       (if miss \/ ~fit021 z then pc = start + 62w /\ post 18 = x /\ post 11 = y
        else pc = (ret && ~~~1w) /\ post 10 = post 18 /\
             signed021 (post 18) = z /\ post 18 && 3w = 0w) /\
       EVERY (λi. post i = regs i)
         [1;2;3;4;7;8;9;13;14;15;16;17;19;20;21;22;23;24;25;26;27;29;30;31]
End

Definition byteArity021_def:
 byteArity021 sub m ex regs <=>
   let start = entry_pc021 sub in
   case byteRun021 2 m ex start regs of
     NONE => F
   | SOME (pc,post) => pc = start + 6w /\ post 6 = 2w /\
                        post 12 = regs 12 /\ post 18 = regs 18 /\ post 8 = regs 8
End

val goals = [
 ("installed_function", “!sub m ex regs y ret.
    installed021 sub m ex /\ frame021 (readLE021 8 m) regs y ret ==>
    byteFunction021 sub m ex regs y ret”),
 ("installed_wrong_count", “!sub m ex regs.
    installed021 sub m ex /\ regs 12 <> 2w ==> byteArity021 sub m ex regs”),
 ("installed_witness", “!sub y ret. ?m ex regs.
    installed021 sub m ex /\ frame021 (readLE021 8 m) regs y ret /\
    regs 0 = 0w /\ regs 18 = 28w”)
];
