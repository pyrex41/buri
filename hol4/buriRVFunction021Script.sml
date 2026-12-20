open HolKernel Parse boolLib bossLib arithmeticTheory listTheory wordsTheory
     wordsLib integerTheory intLib optionTheory buriRVEntryStepTheory
     buriRVArithmetic021Theory buriRVDispatchTheory;
val _ = new_theory "buriRVFunction021";
val _ = numLib.prefer_num();

(* Follow the computed PC. There is no supplied trace of successor PCs.
   The two entry addresses select the fixed code captured in the guest.
   Memory is a separate, read-only parameter. *)
(* Materialize the architectural register file between steps. The decoder
   only issues indices 0..31. No observation is made outside that range. *)
Definition from_bank021_def:
 from_bank021 bank i : word64 = if i < 32 then EL i bank else 0w
End

Definition follow_bank021_def:
 (follow_bank021 0 mem pc bank = SOME (pc,from_bank021 bank)) /\
 (follow_bank021 (SUC n) mem pc bank =
    case fetch_trace pc of
      NONE => NONE
    | SOME ins =>
        case rv_step mem ins pc (from_bank021 bank) of
          NONE => NONE
        | SOME (dest,post) => follow_bank021 n mem dest (GENLIST post 32))
End

Definition follow021_def:
 follow021 n mem pc regs = follow_bank021 n mem pc (GENLIST regs 32)
End

(* Reference recursion leaves the register function untouched. *)

Definition direct021_def:
 (direct021 0 mem pc regs = SOME (pc,regs)) /\
 (direct021 (SUC n) mem pc regs =
    case fetch_trace pc of
      NONE => NONE
    | SOME ins =>
        case rv_step mem ins pc regs of
          NONE => NONE
        | SOME (dest,post) => direct021 n mem dest post)
End

Definition agrees021_def:
 agrees021 left right <=>
   case (left,right) of
     (NONE,NONE) => T
   | (SOME ((pc:word64),regs),SOME (pc2,regs2)) =>
       pc = pc2 /\ (!i:num. i < 32 ==> (regs i:word64) = regs2 i)
   | _ => F
End

Definition entry_pc021_def:
 entry_pc021 sub : word64 = if sub then 0x13df60w else 0x13d830w
End

Definition fit021_def:
 fit021 (z:int) <=> -9223372036854775808 <= z /\ z < 9223372036854775808
End

Definition value021_def:
 value021 sub x y = if sub then signed021 x - signed021 y
                     else signed021 x + signed021 y
End

(* x18 carries the first argument. x8 points at the return slot.
   Exact step counts stop before the slow handlers or the caller. *)
Definition function021_def:
 function021 sub mem regs y ret <=>
   let start = entry_pc021 sub; x = regs 18; z = value021 sub x y in
   let miss = (x && 3w <> 0w \/ y && 3w <> 0w) in
   let count = if miss then 7 else if fit021 z then 18 else 14 in
   case follow021 count mem start regs of
     NONE => F
   | SOME (pc,post) =>
       (if miss \/ ~fit021 z then pc = start + 62w /\ post 18 = x /\ post 11 = y
        else pc = (ret && ~~~1w) /\ post 10 = post 18 /\
             signed021 (post 18) = z /\ post 18 && 3w = 0w) /\
       EVERY (λi. post i = regs i)
         [1;2;3;4;7;8;9;13;14;15;16;17;19;20;21;22;23;24;25;26;27;29;30;31]
End

Definition frame021_def:
 frame021 (mem:word64 -> word64 option) (regs:num -> word64) y ret <=>
   regs 12 = 2w /\ regs 8 && 7w = 0w /\
   mem (regs 8 + 24w) = SOME y /\ mem (regs 8) = SOME ret
End

Definition arity_exit021_def:
 arity_exit021 sub mem regs <=>
   let start = entry_pc021 sub in
   case follow021 2 mem start regs of
     NONE => F
   | SOME (pc,post) => pc = start + 6w /\ post 6 = 2w /\
                        post 12 = regs 12 /\ post 18 = regs 18 /\ post 8 = regs 8
End

Definition fixture_regs021_def:
 fixture_regs021 (x:word64) (arity:word64) (i:num) =
   if i = 8 then 0x5dd71188w else if i = 12 then arity else if i = 18 then x else 0w
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 “frame021 read_trace (fixture_regs021 28w 2w) 8w 0x8b658w”,
 “function021 F read_trace (fixture_regs021 28w 2w) 8w 0x8b658w”,
 “function021 T read_trace (fixture_regs021 28w 2w) 8w 0x8b658w”,
 “function021 F read_trace (fixture_regs021 29w 2w) 8w 0x8b658w”,
 “function021 T read_trace (fixture_regs021 0x8000000000000000w 2w) 8w 0x8b658w”,
 “function021 F read_trace (fixture_regs021 0x7ffffffffffffffcw 2w) 8w 0x8b658w”,
 “arity_exit021 T read_trace (fixture_regs021 28w 1w)”,
 “arity_exit021 F read_trace (fixture_regs021 28w 0w)”,
 “~function021 F (λ_. NONE) (fixture_regs021 28w 2w) 8w 0x8b658w”,
 “~function021 T read_trace (fixture_regs021 28w 2w) 8w 0x8b65aw”
 ];
(* Separate both tag failures, both overflow directions and the normal
   return. The arity branch executes before the operand frame is read. *)
Datatype:
 path021 = WrongCount | LeftTag | RightTag | BothTags | AboveMax | BelowMin | Normal
End

Definition exercises021_def:
 exercises021 path sub mem regs y ret <=>
   let x = regs 18; z = value021 sub x y in
   regs 0 = 0w /\
   (if path = WrongCount then regs 12 <> 2w /\ arity_exit021 sub mem regs
    else frame021 mem regs y ret /\ function021 sub mem regs y ret /\
      (case path of
         LeftTag => x && 3w <> 0w /\ y && 3w = 0w
       | RightTag => x && 3w = 0w /\ y && 3w <> 0w
       | BothTags => x && 3w <> 0w /\ y && 3w <> 0w
       | _ => x && 3w = 0w /\ y && 3w = 0w /\
         (case path of AboveMax => 9223372036854775808 <= z
                     | BelowMin => z < -9223372036854775808
                     | _ => fit021 z)))
End

(* Synthetic frames at the sampled addresses. The normal rows use the
   original operand words. *)
Definition example021_def:
 example021 path sub x y count <=>
   exercises021 path sub
     (λaddr. if addr = 0x5dd711a0w then SOME y else read_trace addr)
     (fixture_regs021 x count) y 0x8b658w
End

val _ = List.app (fn tm => if aconv (rhs (concl (EVAL tm))) boolSyntax.T
  then () else raise Fail (term_to_string tm)) [
 “example021 WrongCount F 28w 8w 0w”,
 “example021 WrongCount T 28w 8w 1w”,
 “example021 LeftTag F 29w 8w 2w”,
 “example021 LeftTag T 29w 8w 2w”,
 “example021 RightTag F 28w 9w 2w”,
 “example021 RightTag T 28w 9w 2w”,
 “example021 BothTags F 29w 9w 2w”,
 “example021 BothTags T 29w 9w 2w”,
 “example021 AboveMax F 0x7ffffffffffffffcw 8w 2w”,
 “example021 AboveMax T 0x7ffffffffffffffcw 0xfffffffffffffff8w 2w”,
 “example021 BelowMin F 0x8000000000000000w 0xfffffffffffffff8w 2w”,
 “example021 BelowMin T 0x8000000000000000w 8w 2w”,
 “example021 Normal F 28w 8w 2w”,
 “example021 Normal T 28w 8w 2w”,
 “~example021 WrongCount F 28w 8w 2w”,
 “~example021 RightTag T 29w 8w 2w”,
 “~example021 AboveMax F 0x7ffffffffffffff4w 8w 2w”,
 “~example021 BelowMin T 0x8000000000000008w 8w 2w”
 ];
val _ = export_theory();
