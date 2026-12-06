(* Shen/JIT source profile (decision item 7, DRAFT): the three properties below are
   stated at the level where the source actually decides them, JitBytecode.prim_step,
   not at the KLambda level of JitProfile. Stating them does not show the C runtime
   (prims.c at pin 934cfa5, 0.6) refines them, nor that JitProfile.jit_profile does:
   in particular jit_sys_message collapses almost every exception to "error", so
   property (2) is NOT a property of jit_profile as written. That gap is named, not
   bridged. No axioms; what is not proved locally is Admitted with its gap in one line.
   This file is not in Audit_Jit: Admitted theorems would report their Admitted
   hypotheses there, which is exactly what an audit must not launder. *)
From Stdlib Require Import List ZArith NArith String Bool Lia.
From Buri Require Import JitBytecode JitProfile.
Import ListNotations.
Module JitProfileSrc.
Import JitBytecode.JitBytecode.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(* ---------- (1) absvector length bound ---------- *)
(* prims.c / JitBytecode PAbsvector and PFilledVector: a length is valid exactly when
   0 <= n < 2^48 (281474976710656); the allocated vector has that many cells, each
   the profile's fill, VSym S_shen_fail_ at the bytecode level (JitProfile's
   absvector_fill jit_profile = VSym (of_string "shen.fail!") is its KL shadow). *)
Definition absvector_limit : Z := 281474976710656.
Definition absvector_valid (n : Z) : Prop := 0 <= n < absvector_limit.

Theorem absvector_cells_length : forall (n : Z) (fill : val),
  List.length (repeat fill (Z.to_nat n)) = Z.to_nat n.
Proof. intros n fill. apply repeat_length. Qed.

Theorem absvector_valid_iff_not_rejected : forall n,
  (Z.ltb n 0 || Z.leb absvector_limit n)%bool = false <-> absvector_valid n.
Proof.
  intros n. unfold absvector_valid, absvector_limit.
  rewrite orb_false_iff, Z.ltb_ge, Z.leb_gt. tauto.
Qed.

(* The allocation itself: prim_step PAbsvector [VFix n] on a valid n allocates an
   OVec of Z.to_nat n copies of the fill and returns VVec at the fresh location. *)
Theorem absvector_allocates : forall E ptab m d n,
  absvector_valid n ->
  exists l m', prim_step E ptab m d PAbsvector [VFix n] = MTau m'
    /\ tget l (m_heap m') = Some (OVec (repeat (VSym S_shen_fail_) (Z.to_nat n)))
    /\ List.length (vec_cells m' l) = Z.to_nat n.
Proof. Admitted. (* gap: unfolding alloc/ret_to in prim_step and tget-after-tset on m_heap m' is not yet done *)

Theorem absvector_rejects : forall E ptab m d n,
  ~ absvector_valid n ->
  prim_step E ptab m d PAbsvector [VFix n]
  = raise_v m "absvector: ~S is not a valid length" (VFix n).
Proof. Admitted. (* gap: case split on (Z.ltb n 0 || Z.leb absvector_limit n) against ~ absvector_valid n is not yet connected to prim_step *)

(* ---------- (2) real error-to-string text ---------- *)
(* prims.c / JitBytecode PErrorToString: of an exception, the stored message with
   the carried value shown (show_cut, 60 bytes) in place of ~S, or appended after a
   space when there is no ~S; of VCleared, which simple-error and most raises carry,
   the message itself. Of anything else it raises, naming the value. The KL profile
   has no slot for this text (JitProfile.jit_sys_message), so no KL theorem is claimed. *)
Theorem error_to_string_cleared : forall (h : tree obj) (msg : text),
  exception_text h msg VCleared = msg.
Proof. reflexivity. Qed.

Theorem error_to_string_with_value : forall (h : tree obj) (msg : text) (v : val),
  v <> VCleared ->
  exception_text h msg v
  = match subst_tilde msg (show_cut h v) with
    | Some r => r | None => msg ++ [32%N] ++ show_cut h v end.
Proof. intros h msg v H. destruct v; try reflexivity. exfalso. apply H. reflexivity. Qed.

Theorem error_to_string_non_exception : forall E ptab m d (a : val),
  (forall l, a <> VExn l) ->
  prim_step E ptab m d PErrorToString [a]
  = raise_v m "error-to-string: ~S is not an exception" a.
Proof.
  intros E ptab m d a H. destruct a; try reflexivity.
  exfalso. eapply H. reflexivity.
Qed.

(* Of an exception whose heap cell is present, error-to-string returns that text. *)
Theorem error_to_string_of_exception : forall E ptab m d l msg v,
  tget l (m_heap m) = Some (OExn msg v) ->
  prim_step E ptab m d PErrorToString [VExn l]
  = ret_to m d (VStr (exception_text (m_heap m) msg v)).
Proof. Admitted. (* gap: prim_step's VExn branch must be unfolded past its tget match; the missing-cell MStuck RBadCode case is separate *)

(* ---------- (3) IO: home prefix and stream state ---------- *)
(* prims.c / JitBytecode POpen and PReadFile (shen-jit.read-file): the path the
   environment is asked for is *home-directory* -- the string in that global, or
   nothing when it is absent or not a string -- prepended to the given path.
   No other primitive in prim_step prefixes a path. Streams are OStream cells:
   open makes one (handle, direction, true); close flips it to false and still
   returns []; read-byte needs (SIn, true), write-byte (SOut, true); anything
   else raises naming the stream. The environment's answer to JOpen/JRead/JWrite
   is not modelled here, so effects after a successful request are Admitted. *)
Definition src_home (m : machine) : text :=
  match tget S__home_directory_ (m_gval m) with Some (VStr h) => h | _ => [] end.

Theorem src_home_string : forall m h,
  tget S__home_directory_ (m_gval m) = Some (VStr h) -> src_home m = h.
Proof. intros m h H. unfold src_home. rewrite H. reflexivity. Qed.

Theorem src_home_none : forall m,
  tget S__home_directory_ (m_gval m) = None -> src_home m = [].
Proof. intros m H. unfold src_home. rewrite H. reflexivity. Qed.

Theorem src_home_non_string : forall m v,
  tget S__home_directory_ (m_gval m) = Some v ->
  (forall h, v <> VStr h) -> src_home m = [].
Proof.
  intros m v H Hv. unfold src_home. rewrite H. destruct v; try reflexivity.
  exfalso. eapply Hv. reflexivity.
Qed.

Theorem open_requests_home_path : forall E ptab m d ps,
  exists k, prim_step E ptab m d POpen [VStr ps; VSym S_out]
            = MIO (JOpen (src_home m ++ ps) SOut) k.
Proof. Admitted. (* gap: POpen's direction dispatch (Pos.eqb s S_out) and its go continuation are not yet unfolded *)

Theorem read_file_requests_home_path : forall E ptab m d ps as_list,
  exists k, prim_step E ptab m d PReadFile [VStr ps; as_list]
            = MIO (JReadFile (src_home m ++ ps)) k.
Proof. Admitted. (* gap: PReadFile is a port primitive (PReadFile branch), not yet unfolded against src_home *)

(* A stream cell that is closed, or in the wrong direction, is refused locally:
   no environment request is made. *)
Theorem read_byte_refuses_non_input : forall E ptab m d l h dr is_open,
  tget l (m_heap m) = Some (OStream h dr is_open) ->
  (dr = SOut \/ is_open = false) ->
  prim_step E ptab m d PReadByte [VStream l]
  = raise_v m "read-byte: ~S is not an open input stream" (VStream l).
Proof.
  intros E ptab m d l h dr is_open H Hbad.
  unfold prim_step. rewrite H. destruct dr, is_open; try reflexivity.
  destruct Hbad as [Hbad | Hbad]; discriminate.
Qed.

Theorem write_byte_refuses_non_output : forall E ptab m d b l h dr is_open,
  tget l (m_heap m) = Some (OStream h dr is_open) ->
  (dr = SIn \/ is_open = false) ->
  prim_step E ptab m d PWriteByte [b; VStream l]
  = raise_v m "write-byte: ~S is not an open output stream" (VStream l).
Proof.
  intros E ptab m d b l h dr is_open H Hbad.
  unfold prim_step. rewrite H. destruct dr, is_open; try reflexivity.
  destruct Hbad as [Hbad | Hbad]; discriminate.
Qed.

Theorem close_of_closed_stream : forall E ptab m d l h dr,
  tget l (m_heap m) = Some (OStream h dr false) ->
  prim_step E ptab m d PClose [VStream l] = ret_to m d VNil.
Proof.
  intros E ptab m d l h dr H. unfold prim_step. rewrite H. reflexivity.
Qed.

(* What a successful open installs: a fresh cell holding an open output stream. *)
Theorem open_installs_open_stream : forall E ptab m d ps h,
  exists l m', (exists k, prim_step E ptab m d POpen [VStr ps; VSym S_out]
             = MIO (JOpen (src_home m ++ ps) SOut) k /\ k (JOpened h) = m')
    /\ tget l (m_heap m') = Some (OStream h SOut true).
Proof. Admitted. (* gap: the JOpened continuation (alloc of OStream, swrite of VStream) is inside prim_step's MIO continuation and not yet extracted *)

End JitProfileSrc.
