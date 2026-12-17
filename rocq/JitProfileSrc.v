(* v0.16 source profile (decision item 7). The KL source under jit_rules uses the
   bytecode absvector bound, returns the rendered message for that rejection and for
   a closed stream, and models *home-directory* plus per-stream open/direction.
   Limits, each stated where it is proved:
   - exn does not carry an offending value, so error-to-string of XPrim returns the
     template. Bytecode exception_text substitutes ~S. Equality is proved when the
     bytecode value is VCleared, and when the source exception is XUser of the
     rendered text.
   - a non-integer absvector argument raises the unsubstituted template. Exact
     rendering is proved for VFix.
   - a stream that fails the direction or open check raises; a value that is not a
     stream stays XPrim (dom). The bytecode raises a typed message for that too.
   - close's failure response raises XIO and does not update the record. The
     bytecode clears OPEN before the request, including when the flush fails.
   - stream records live in gvals. This file does not claim GvalsRel preservation. *)
From Stdlib Require Import List ZArith NArith PArith Bool String.
From Buri Require Import Observation KLSyntax KLValue KLSemantics KLPort JitBytecode JitProfile.
Import ListNotations.
Module JitProfileSrc.
Import Observation.Observation KLSyntax.KLSyntax KLValue.KLValue KLSemantics.KLSemantics KLPort.KLPort
 JitProfile.JitProfile.
Module B := JitBytecode.JitBytecode.
Local Open Scope Z_scope.

Definition abs_bound : Z := 281474976710656.
Definition abs_rejected (n : Z) : bool := (Z.ltb n 0 || Z.leb abs_bound n)%bool.

Theorem text_bridge : forall s, of_string s = B.t s.
Proof. intros s. unfold of_string, B.t. reflexivity. Qed.

Theorem abs_bound_pow : abs_bound = Z.pow 2 48.
Proof. vm_compute. reflexivity. Qed.

Theorem sym_in : B.sym_of_text (of_string "in") = B.S_in.
Proof. vm_compute. reflexivity. Qed.
Theorem sym_out : B.sym_of_text (of_string "out") = B.S_out.
Proof. vm_compute. reflexivity. Qed.
Theorem sym_home : B.sym_of_text (of_string "*home-directory*") = B.S__home_directory_.
Proof. vm_compute. reflexivity. Qed.
Theorem sym_fail : B.sym_of_text (of_string "shen.fail!") = B.S_shen_fail_.
Proof. vm_compute. reflexivity. Qed.

Lemma show_fix : forall h f z, B.show h (S f) (B.VFix z) = B.to_string_atom (B.VFix z).
Proof. intros. reflexivity. Qed.

Lemma show_stream : forall h f l, B.show h (S f) (B.VStream l) = B.t "#<stream>".
Proof. intros. reflexivity. Qed.

Theorem cleared_renders : forall h msg, B.exception_text h msg B.VCleared = msg.
Proof. intros. reflexivity. Qed.

Theorem abs_reject_renders : forall h n,
 B.exception_text h (B.t "absvector: ~S is not a valid length") (B.VFix n) = absvector_reject_text n.
Proof.
 intros h n. unfold absvector_reject_text, B.exception_text, B.show_cut.
 rewrite (show_fix h 63 n), (show_fix B.Leaf 63 n). reflexivity.
Qed.

Theorem read_bad_renders : forall h l,
 B.exception_text h (B.t "read-byte: ~S is not an open input stream") (B.VStream l) = read_bad_msg.
Proof.
 intros h l. unfold read_bad_msg, B.exception_text, B.show_cut.
 rewrite (show_stream h 63 l), (show_stream B.Leaf 63 1). reflexivity.
Qed.

Theorem write_bad_renders : forall h l,
 B.exception_text h (B.t "write-byte: ~S is not an open output stream") (B.VStream l) = write_bad_msg.
Proof.
 intros h l. unfold write_bad_msg, B.exception_text, B.show_cut.
 rewrite (show_stream h 63 l), (show_stream B.Leaf 63 1). reflexivity.
Qed.

Lemma abs_accept_nonneg : forall n, abs_rejected n = false -> Z.leb 0 n = true.
Proof.
 intros n H. unfold abs_rejected in H. apply Bool.orb_false_elim in H as [Hn _].
 apply Z.ltb_ge in Hn. apply Z.leb_le. exact Hn.
Qed.

Theorem src_abs_reject : forall sealed s n, abs_rejected n = true ->
 prim_rule_r (jit_rules sealed) jit_profile PAbsvector [VNum (NInt n)] s =
  throw (XUser (absvector_reject_text n)).
Proof.
 intros sealed s n H. unfold prim_rule_r, rule_absvector_port, abs_rejected in *.
 cbn [vec_limit vec_reject jit_rules]. rewrite H. reflexivity.
Qed.

Theorem src_abs_accept : forall sealed s n, abs_rejected n = false ->
 prim_rule_r (jit_rules sealed) jit_profile PAbsvector [VNum (NInt n)] s =
  ret (VVec (List.length (heap s)))
   (Store (heap s ++ [repeat (absvector_fill jit_profile) (Z.to_nat n)]) (gvals s) (gfuns s)).
Proof.
 intros sealed s n H. unfold prim_rule_r, rule_absvector_port.
 cbn [vec_limit jit_rules]. rewrite H. unfold rule_absvector.
 rewrite (abs_accept_nonneg n H). cbn [alloc_ok jit_profile heap_limit]. reflexivity.
Qed.

Lemma tget_tset_same : forall (A : Type) (k : positive) (x : A) (m : B.tree A),
 B.tget k (B.tset k x m) = Some x.
Proof.
 intros A k x m. revert x m. induction k as [k IH|k IH|]; intros x m; destruct m; cbn; auto.
Qed.

Theorem byt_abs_reject : forall E h m d n, abs_rejected n = true -> B.m_handlers m = [] ->
 let '(l, m') := B.alloc m (B.OExn (B.t "absvector: ~S is not a valid length") (B.VFix n)) in
 B.prim_step E h m d B.PAbsvector [B.VFix n] = B.MFinal (B.FError (B.VExn l)) m'.
Proof.
 intros E h m d n Hr Hh. unfold abs_rejected in Hr.
 unfold B.prim_step, B.raise_v, B.raise. rewrite Hr, Hh. reflexivity.
Qed.

Theorem byt_abs_cell : forall m n,
 let '(l, m') := B.alloc m (B.OExn (B.t "absvector: ~S is not a valid length") (B.VFix n)) in
 B.tget l (B.m_heap m') = Some (B.OExn (B.t "absvector: ~S is not a valid length") (B.VFix n)).
Proof. intros m n. unfold B.alloc. cbn [B.m_heap B.m_next]. apply tget_tset_same. Qed.

Theorem byt_abs_accept : forall E h m d n, abs_rejected n = false ->
 B.prim_step E h m d B.PAbsvector [B.VFix n] =
  let '(l, m') := B.alloc m (B.OVec (repeat (B.VSym B.S_shen_fail_) (Z.to_nat n))) in
  B.ret_to m' d (B.VVec l).
Proof.
 intros E h m d n Hr. unfold abs_rejected in Hr. unfold B.prim_step. rewrite Hr. reflexivity.
Qed.

Theorem src_ets_user : forall sealed s t,
 prim_rule_r (jit_rules sealed) jit_profile PErrorToString [VExn (XUser t)] s = ret (VStr t) s.
Proof. intros. reflexivity. Qed.

Theorem src_ets_hd : forall sealed s,
 prim_rule_r (jit_rules sealed) jit_profile PErrorToString [VExn (XPrim PHd)] s =
  ret (VStr (jit_sys_message (XPrim PHd))) s.
Proof. intros. unfold prim_rule_r, prim_rule, rule_error_to_string. reflexivity. Qed.

Theorem hd_template_cleared : forall h,
 B.exception_text h (jit_sys_message (XPrim PHd)) B.VCleared = jit_sys_message (XPrim PHd).
Proof. intros. apply cleared_renders. Qed.

Theorem hd_template_bytes : jit_sys_message (XPrim PHd) = B.t "hd: ~S is not a pair".
Proof. unfold jit_sys_message. apply text_bridge. Qed.

Theorem src_open_home : forall sealed s path home,
 lookup home_name (gvals s) = Some (VStr home) ->
 exists k, prim_rule_r (jit_rules sealed) jit_profile POpen [VStr path; VSym (kw "in")] s =
  PIO (QOpen (home ++ path) DIn) k /\
  k (ROpened 1%N) = ORet (VStream 1%N) (bind_stream s 1%N DIn true) /\
  k (RFailed ENoEntity) = OThrow (XIO ENoEntity).
Proof.
 intros sealed s path home Hl. unfold prim_rule_r, rule_open_port, open_go, home_of.
 cbn [track_streams jit_rules]. rewrite Hl. unfold kw. rewrite text_eqb_refl.
 exists (fun r => match r with
  | ROpened h => ORet (VStream h) (bind_stream s h DIn true) | r => io_fail r end).
 split; [reflexivity|]. split; reflexivity.
Qed.

Theorem byt_open_home : forall E h m d home path,
 B.tget B.S__home_directory_ (B.m_gval m) = Some (B.VStr home) ->
 exists k, B.prim_step E h m d B.POpen [B.VStr path; B.VSym B.S_in] =
  B.MIO (B.JOpen (home ++ path) B.SIn) k.
Proof.
 intros E h m d home path Hl. unfold B.prim_step. rewrite Hl. reflexivity.
Qed.

Theorem src_read_closed : forall sealed s h,
 stream_open_dir s h (kw "in") = false ->
 prim_rule_r (jit_rules sealed) jit_profile PReadByte [VStream h] s = throw (XUser read_bad_msg).
Proof.
 intros sealed s h Hs. unfold prim_rule_r, rule_read_port.
 cbn [track_streams read_bad jit_rules]. rewrite Hs. reflexivity.
Qed.

Theorem src_write_closed : forall sealed s b h,
 stream_open_dir s h (kw "out") = false ->
 prim_rule_r (jit_rules sealed) jit_profile PWriteByte [b; VStream h] s = throw (XUser write_bad_msg).
Proof.
 intros sealed s b h Hs. unfold prim_rule_r, rule_write_byte_r.
 cbn [track_streams write_bad jit_rules]. rewrite Hs. reflexivity.
Qed.

Theorem src_close_closed : forall sealed s h, stream_is_open s h = false ->
 prim_rule_r (jit_rules sealed) jit_profile PClose [VStream h] s = ret VNil s.
Proof.
 intros sealed s h Hs. unfold prim_rule_r, rule_close_port.
 cbn [track_streams jit_rules]. rewrite Hs. reflexivity.
Qed.

Theorem src_close_open : forall sealed s h, stream_is_open s h = true ->
 exists k, prim_rule_r (jit_rules sealed) jit_profile PClose [VStream h] s = PIO (QClose h) k /\
  k RClosed = ORet VNil (mark_closed s h).
Proof.
 intros sealed s h Hs. unfold prim_rule_r, rule_close_port. cbn [track_streams jit_rules].
 rewrite Hs. eexists. split; reflexivity.
Qed.

Theorem src_read_open : forall sealed s h, stream_open_dir s h (kw "in") = true ->
 exists k, prim_rule_r (jit_rules sealed) jit_profile PReadByte [VStream h] s = PIO (QRead h 1%N) k /\
  k REof = ORet (VNum (NInt (-1))) s.
Proof.
 intros sealed s h Hs. unfold prim_rule_r, rule_read_port, rule_read_byte.
 cbn [track_streams jit_rules]. rewrite Hs. eexists. split; reflexivity.
Qed.

Theorem byt_read_closed : forall E h m d l,
 B.m_handlers m = [] ->
 match B.tget l (B.m_heap m) with Some (B.OStream _ B.SIn true) => False | _ => True end ->
 exists loc m', B.prim_step E h m d B.PReadByte [B.VStream l] = B.MFinal (B.FError (B.VExn loc)) m' /\
  B.tget loc (B.m_heap m') = Some (B.OExn (B.t "read-byte: ~S is not an open input stream") (B.VStream l)).
Proof.
 intros E hp m d l Hh Hbad.
 unfold B.prim_step, B.raise_v, B.raise. rewrite Hh.
 destruct (B.tget l (B.m_heap m)) as [o|].
 - destruct o as [cells|bs|c caps|msg v|hdl dir op].
   + unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
   + unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
   + unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
   + unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
   + destruct dir; destruct op.
     * exfalso. exact Hbad.
     * unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
     * unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
     * unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
 - unfold B.alloc. cbn [B.m_heap B.m_next]. eexists. eexists. split; [reflexivity|apply tget_tset_same].
Qed.

Theorem byt_close_closed : forall E h m d l,
 match B.tget l (B.m_heap m) with Some (B.OStream _ _ true) => False | _ => True end ->
 B.prim_step E h m d B.PClose [B.VStream l] = B.ret_to (B.set_rest m []) d B.VNil.
Proof.
 intros E hp m d l Hbad. unfold B.prim_step.
 destruct (B.tget l (B.m_heap m)) as [o|]; [|reflexivity].
 destruct o as [cells|bs|c caps|msg v|hdl dir op]; try reflexivity.
 destruct op; [exfalso; exact Hbad|reflexivity].
Qed.

Theorem byt_read_open : forall E h m d l hd,
 B.tget l (B.m_heap m) = Some (B.OStream hd B.SIn true) ->
 exists k, B.prim_step E h m d B.PReadByte [B.VStream l] = B.MIO (B.JRead hd) k.
Proof. intros E hp m d l hd Ht. unfold B.prim_step. rewrite Ht. eexists. reflexivity. Qed.

Theorem byt_close_open : forall E h m d l hd dir,
 B.tget l (B.m_heap m) = Some (B.OStream hd dir true) ->
 exists k m1, B.prim_step E h m d B.PClose [B.VStream l] = B.MIO (B.JClose hd) k /\
  B.tget l (B.m_heap m1) = Some (B.OStream hd dir false) /\
  k B.JDone = B.set_stack m1 (B.swrite m1 d B.VNil).
Proof.
 intros E hp m d l hd dir Ht. unfold B.prim_step. rewrite Ht.
 exists (fun r => match r with
  | B.JFailed => match B.raise_s (B.set_heap m (B.tset l (B.OStream hd dir false) (B.m_heap m))) "close: the write failed" with
      | B.MTau m' => m' | _ => B.set_heap m (B.tset l (B.OStream hd dir false) (B.m_heap m)) end
  | _ => B.set_stack (B.set_heap m (B.tset l (B.OStream hd dir false) (B.m_heap m)))
           (B.swrite (B.set_heap m (B.tset l (B.OStream hd dir false) (B.m_heap m))) d B.VNil) end).
 exists (B.set_heap m (B.tset l (B.OStream hd dir false) (B.m_heap m))).
 split; [reflexivity|]. split; [unfold B.set_heap; cbn [B.m_heap]; apply tget_tset_same|reflexivity].
Qed.

End JitProfileSrc.
