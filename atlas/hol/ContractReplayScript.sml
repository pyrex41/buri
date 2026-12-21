open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

open OnlineContractTheory IssuedContractTheory;
val _=new_theory "ContractReplay";
fun decode ("pair"::xs) =
 let val (a,ys)=decode xs val (b,zs)=decode ys
 in (irule holds_pair >> conj_tac >| [a,b],zs) end
 | decode ("wild"::xs) = (irule holds_any,xs)
 | decode ("exact"::xs) = (irule holds_literal,xs)
 | decode _ = raise Fail "invalid shape proof";
val stream=TextIO.openIn "contracts.trace";
val (intro,[])=decode (String.tokens Char.isSpace (TextIO.inputAll stream));
val _=TextIO.closeIn stream;
fun lines f =
 let val inp=TextIO.openIn f
     fun loop acc = case TextIO.inputLine inp of NONE => rev acc | SOME s=>loop(s::acc)
 in loop [] before TextIO.closeIn inp end;

Theorem thorn_spine:
 holds (shapeD (shapeD (quoteD s) (Sym 9)) (quoteD Nil)) (Cell (Cell s x) Nil)
Proof intro
QED
Inductive readsC:
[~leaf:] readsC n base (enc [Sym 19;Sym 57]) (quoteD s) (enc [Sym 19;Sym 116])
 pickBody (Lit s)
[~under:] readsC (SUC n) base a b t e r ⇒
 readsC n base (enc [Sym 167;Sym 187;Sym x;a])
 (enc [Sym 167;quoteD (enc [Sym 187;originC n]);Sym x;b])
 (enc [Sym 175;originC n;Sym 187;t]) (Lam n (SOME x) e)
 (Local (base+n) (Lit (Num 0)) (Lam n (SOME x) (SeqK (Var (base+n)) r)))
End
Theorem reads_chain:
 ∀xs n. readsC n base (rawC xs) (residualC n xs s) (trailC n xs)
 (srcC (stackFor n base xs) pickBody) (dstC (stackFor n base xs) (Lit s))
Proof
 Induct >> simp [rawC_def,residualC_def,trailC_def,stackFor_def,srcC_def,dstC_def] >>
 metis_tac [readsC_rules]
QED
fun loadBundle file =
 let val data=ListPair.mapEq (fn (s,ty)=>Parse.typedTerm [QUOTE s] ty)
      (lines file,[“:datum”,“:datum”,“:num list”,“:(num # claim) list”,“:claim”,“:evidence”,“:evidence”])
 in if List.all (null o free_vars) data then data else raise Fail "open proof" end;
fun goal [src,dst,xs,ctx,post,arg,leaf] =
 “^src = programC (rawC ^xs) ∧
  ^dst = outputC (Num 40) (residualC 0 ^xs (Num 40)) (trailC 0 ^xs) ∧
  ^ctx = [(113,ExactV (Num 40));(36,AnyV)] ∧ ^post = pairClaim (Num 40) ∧
  ^arg = argProof (Num 40) ∧ ^leaf = leafProof (Num 40) ∧
  sealC [(57,^post)] (stackOf ^xs) pickBody (Num 40) ^leaf ∧
  passC (fullC ^xs) (slimC ^xs (Num 40)) N [(113,Num 40);(36,x)] 186
    (More (packet (Var 113)) (Lit Nil)) [(36,x)] 186 (More (packet (Lit (Num 40))) (Lit Nil))
    ^ctx (PairV ^post (ExactV Nil)) ^arg ∧
  acalls [F;F;F;F;F] [^src;Num 40] ^dst”
 | goal _ = raise Fail "bundle";
val replayTac =
 simp [GSYM argProof_def,GSYM pairClaim_def,GSYM leafProof_def,seal_chain,pass_chain] >>
 simp [programC_def,outputC_def,rawC_def,residualC_def,trailC_def,originC_def,edgeC_def,
 keysS_def,enc_def,quoteD_def,shapeD_def];
fun run file =
 let val terms as [a,b,xs,_,_,_,_]=loadBundle file
     val eqs=prove(“^a = programC (rawC ^xs) ∧ ^b = outputC (Num 40) (residualC 0 ^xs (Num 40)) (trailC 0 ^xs)”,replayTac)
 in (goal terms,simp [eqs,onlineC] >> replayTac) end;
val (saved,stac)=run "saved.data";
Theorem saved_bundle: ^saved
Proof stac
QED
val (nested,ntac)=run "nested.data";
Theorem nested_bundle: ^nested
Proof ntac
QED
val _=export_theory();
