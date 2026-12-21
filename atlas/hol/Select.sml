(* The candidate is untrusted. Only an exact, closed admission theorem
   can select a linked artifact. A missing or stale proof always falls back. *)
open HolKernel Parse boolLib bossLib listTheory SpecializeTheory MachineTheory
 ClockTheory InlineTheory PublishTheory GateTheory;
structure AtlasSelect = struct
fun sealed th =
 null(hyp th) andalso null(free_vars(concl th)) andalso
 (Tag.isEmpty(Thm.tag th) orelse Tag.isDisk(Thm.tag th))
fun select p i s proposal =
 let val _=if List.all (null o free_vars) [p,i,s] then () else raise Fail "open input"
     fun fallback () =
       let val goal=“publish ^p ^i ^s (specialize ^p ^i ^s)”
           val localProof=prove(goal,simp [publish_baseline])
       in (false,localProof) end
     val (linked,proof)=case proposal of
       NONE => fallback ()
     | SOME(q,j,th) =>
         if sealed th andalso aconv (concl th) “publish ^p ^i ^s (Linked ^q ^j)”
         then (true,th) else fallback ()
     val result=MATCH_MP publish_sound proof
     val _=if sealed proof andalso sealed result then () else raise Fail "unsealed result"
 in (linked,rand(concl proof),proof,result) end
end;
