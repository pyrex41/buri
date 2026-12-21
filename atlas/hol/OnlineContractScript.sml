open HolKernel Parse boolLib bossLib listTheory alistTheory arithmeticTheory SpecializeTheory MachineTheory HeapTheory RetimingTheory DialogTheory Pure5Theory Checked5Theory;open GuardedTheory BackEdge4Theory Dispatch5Theory RawTheory ActiveKeysTheory ActiveSearchTheory ReconstructTheory AllocationKeysTheory Selection5Theory;

open Fundamental4Theory Gap5Theory Inter6Theory Pruning6Theory Checked6Theory;

open Vector6Theory ShapeReplayTheory ShapeWireTheory ShapeGapTheory;
open AutoEscapeTheory ContractTheory ContractCallTheory;
open ContractCaptureTheory ContractDriverTheory Work5Theory RowsShapeTheory Link6Theory;

val _=new_theory "OnlineContract";
val vr=“[F;T;F;T;F;T]”;
val dr=“[F;F;T;T;T;T]”;
Definition originC_def:
 (originC 0 = enc [Sym 186]) ∧
 (originC (SUC n) = Cell (Num 0) (originC n))
End
Theorem sitesC:
 ∀n m. originC n = originC m ⇔ n = m
Proof Induct >> Cases_on ‘m’ >> simp [originC_def,enc_def]
QED
Definition rawC_def:
 (rawC [] = enc [Sym 19;Sym 57]) ∧
 (rawC (x::xs) = enc [Sym 167;Sym 187;Sym x;rawC xs])
End
Definition residualC_def:
 (residualC n [] s = quoteD s) ∧
 (residualC n (x::xs) s = enc [Sym 167;quoteD (enc [Sym 187;originC n]);Sym x;residualC (SUC n) xs s])
End
Definition trailC_def:
 (trailC n [] = enc [Sym 19;Sym 116]) ∧
 (trailC n (x::xs:num list) = enc [Sym 175;originC n;Sym 187;trailC (SUC n) xs])
End
Theorem drive_chain:
 ∀xs n ns ps. ¬MEM 57 xs ∧ acalls ^vr [Sym 57;ns;ps] (packetView s) ⇒
 acalls ^dr [rawC xs;ns;ps;h;originC n] (Cell (residualC n xs s) (trailC n xs))
Proof
 Induct >> simp [rawC_def,residualC_def,trailC_def] >> rpt strip_tac
 >- metis_tac [head_drive] >>
 irule drive_captureC >> simp [GSYM originC_def] >>
 first_x_assum irule >> simp [] >> metis_tac [lookup_skip]
QED
Theorem scan_chain:
 ∀xs n. scan F (residualC n xs s) []
Proof
 Induct >> simp [residualC_def,enc_def,quoteD_def,scan_quote] >> rpt strip_tac >>
 irule scan_compound >> simp [] >> irule scan_front >> simp [scan_quote] >>
 irule scan_front >> simp [scan_atom,scan_last]
QED
Theorem source_sitesC:
 ∀xs n j. j < LENGTH xs ⇒ MEM (originC (n+j)) (sites6 (residualC n xs s))
Proof
 Induct >> simp [residualC_def] >> rpt gen_tac >> Cases_on ‘j’ >>
 simp [emitted6,ADD_CLAUSES] >> rpt strip_tac >>
 first_x_assum (qspecl_then [‘SUC n’,‘n'’] mp_tac) >> simp [enc_def,sites6_def,ADD_CLAUSES,ADD_COMM]
QED
Theorem onlineC:
 ¬MEM 57 xs ⇒
 (acalls [F;F;F;F;F] [programC (rawC xs);s] out ⇔
 out = outputC s (residualC 0 xs s) (trailC 0 xs))
Proof
 strip_tac >>
 ‘acalls [F;F;F;F;F] [programC (rawC xs);s] (outputC s (residualC 0 xs s) (trailC 0 xs))’ by
 (irule two_rowsC >> reverse conj_tac
  >- (mp_tac (Q.SPECL [‘xs’,‘0’,‘enc [Sym 57]’,‘enc [packetKey s]’]
        (Q.INST [‘h’|->‘historyC s’] drive_chain)) >> simp [originC_def,lookup_start]) >>
  mp_tac (MATCH_MP (GEN_ALL Work5Theory.w_scan_run)
     (Q.SPECL [‘xs’,‘0’] (Q.INST [‘s’|->‘s’] scan_chain))) >>
  simp [pushes_def] >> metis_tac []) >>
 metis_tac [Work5Theory.w_unique_call]
QED
val _=export_theory();



