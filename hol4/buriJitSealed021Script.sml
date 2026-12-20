(* Shen-JIT v0.21 src/runtime/
   loader.c ac411dd49ca70f0c522e616a7ed039ae7390f0884533fbf12a24889bc6e77c6a
   jit.c    b46fb0234a4783631ccda420bc9e4ba77c6d25203c3b4f216cc92856fe74cb8e
   Local projection for valid f/F operands. Symbols identify their cells,
   procedure identities are opaque, NONE means any non-procedure cell.
   Assume valid indices, unique pending slots still holding their symbols,
   sequential observations and immutable targets during shared execution.
   Excludes decoding, GC, concurrent memory semantics, native emission,
   call execution, publication checks and source correspondence proofs. *)
open alistTheory pred_setTheory HolKernel Parse boolLib bossLib listTheory optionTheory;
val _ = new_theory "buriJitSealed021";

Datatype:
 slot021 = Waiting021 num | Bound021 num | OtherConst021
End
Datatype:
 site021 = Mutable021 num | Sealed021 num
End
Datatype:
 loadError021 = Earlier021 | NoMemory021 | Missing021
End

(* loader.c:130-145,198-209. cache is a unique association list.
   OtherConst021 stands for unrelated constants. Snapshot before emit.
   The two allocation outcomes only matter on a cache miss. *)
Definition operand021_def:
 operand021 sealed sym reserve push (pool,cache,pending,called) =
   if ~sealed then
     (INL (Mutable021 sym),pool,cache,pending,sym INSERT called)
   else case ALOOKUP cache sym of
     SOME idx => (INL (Sealed021 idx),pool,cache,pending,called)
   | NONE =>
     if reserve /\ push then
       let idx = LENGTH pool in
         (INL (Sealed021 idx),pool ++ [Waiting021 sym],
          (sym,idx)::cache,pending ++ [(idx,sym)],called)
     else (INR NoMemory021,pool,cache,pending,called)
End

(* loader.c:68-73,460-480,526-529,562-566. Consume pending in order.
   Stage 0 passes F. Install passes T with cells before publication.
   An earlier error inhibits subsequent bindings, preserving first error. *)
Definition finish021_def:
 (finish021 forward (cells:num -> num option) [] err (pool,cache) =
    (err,pool,cache)) /\
 (finish021 forward cells ((idx,sym)::rest) err (pool,cache) =
    case (err,cells sym) of
      (NONE,SOME proc) =>
        finish021 forward cells rest NONE (LUPDATE (Bound021 proc) idx pool,cache)
    | _ =>
        finish021 forward cells rest
          (if forward \/ IS_SOME err then err else SOME Missing021)
          (pool,FILTER (λentry. FST entry <> sym) cache))
End

(* jit.c:556-576. Resolution can also occur during compilation.
   A successful late bind updates only this slot, leaving cache alone. *)
Definition resolve021_def:
 resolve021 cells idx pool =
   case EL idx pool of
     Waiting021 sym =>
       (case cells sym of
          NONE => (Waiting021 sym,pool)
        | SOME proc => (Bound021 proc,LUPDATE (Bound021 proc) idx pool))
   | value => (value,pool)
End
Datatype:
 callee021 = Ready021 num | Undefined021 num | NotProc021 | InvalidSlot021
End
(* jit.c:1884-1911. Observe through the slow-path check only.
   For already resolved fast paths, resolve021 is an identity read. *)
Definition dispatch021_def:
 (dispatch021 cells (Mutable021 sym) pool =
    ((case cells sym of NONE => NotProc021 | SOME proc => Ready021 proc),pool)) /\
 (dispatch021 cells (Sealed021 idx) pool =
    let (value,next) = resolve021 cells idx pool in
      ((case value of Bound021 proc => Ready021 proc
                    | Waiting021 sym => Undefined021 sym
                    | OtherConst021 => InvalidSlot021),next))
End

(* Ground regression controls only. *)
fun check021 tm =
  if aconv (rhs (concl (EVAL tm))) boolSyntax.T then ()
  else raise Fail ("sealed control failed " ^ term_to_string tm);
val _ = List.app check021 [
  “operand021 T 2 F F ([Waiting021 2],[(2,0)],[(0,2)],{}) =
    (INL (Sealed021 0),[Waiting021 2],[(2,0)],[(0,2)],{})”,
  “operand021 T 2 T F ([],[],[],{}) = (INR NoMemory021,[],[],[],{})”,
  “operand021 T 2 T T ([Waiting021 2],[],[],{}) =
    (INL (Sealed021 1),[Waiting021 2;Waiting021 2],[(2,1)],[(1,2)],{})”,
  “finish021 F (λs. if s = 2 then NONE else SOME 7)
     [(0,1);(1,2);(2,3)] NONE
     ([Waiting021 1;Waiting021 2;Waiting021 3],[(3,2);(2,1);(1,0)]) =
    (SOME Missing021,[Bound021 7;Waiting021 2;Waiting021 3],[(1,0)])”,
  “finish021 T (λs. NONE) [(0,2)] NONE ([Waiting021 2],[(2,0)]) =
    (NONE,[Waiting021 2],[])”,
  “dispatch021 (λs. NONE) (Sealed021 0) [Waiting021 2] =
    (Undefined021 2,[Waiting021 2])”,
  “dispatch021 (λs. SOME 7) (Sealed021 0) [Waiting021 2] =
    (Ready021 7,[Bound021 7])”,
  “dispatch021 (λs. SOME 9) (Sealed021 0) [Bound021 7] =
    (Ready021 7,[Bound021 7])”,
  “dispatch021 (λs. SOME 9) (Mutable021 2) [Bound021 7] =
    (Ready021 9,[Bound021 7])”
];
val _ = export_theory ();
