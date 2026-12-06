(* DRAFT -- paint sketch, may not compile. No new axioms, nothing Admitted.
   Stage-0 pipeline judge: one verdict per stage 0 definition, wiring every
   already-proved front checker (see docs/paint/pipeline-judge.md for the
   included / deliberately-left-out lists) in front of the existing emit
   judge. This file claims NO new theorem: the would-be soundness statement
   is sketched in a comment at the bottom, not stated as a Theorem, because
   the composition glue (one D, one sealed list, FrontHyps / HT / HP for
   share, fuel choices) has not been discharged in this form.

   The validated count is UNKNOWN until this judge is actually run over the
   stage 0 files (tests/shen-jit/pipeline_judge.py). No count is written
   here, and none may be copied in from any other judge's tally: acceptance
   below is the *disjunction* of the front checkers on the share->norm link
   conjoined with share and emit acceptance, a set no existing tally counts.

   Pipeline per definition (form, share witness, norm witness, code object):
     1. share link   : JitFrontShare.judge_share / check_share
                       (source body -> share body; KRef, judge_share_sound,
                       modulo its stated D premises: thaw/hd/tl in D, D_wf)
     2. front link   : share body -> erase(norm witness), accepted if ANY of
                       the proved checkers accepts (each is separately sound
                       to KRef, so a disjunction is the honest composition
                       available without a new transitivity/composition proof):
                         - JitFrontSugar.chk_front      (chk_front_sound)
                         - JitFrontCopyFold.cf_chk      (cf_chk_sound)
                         - JitFrontCopyFold.cc no_hook  (copy_chk_sound;
                           subsumes cf_chk, kept so the wiring is explicit)
                         - JitFrontD.aeq []             (JitFrontInline.aeq_sound)
                         - Prolog rules through JitFrontCheck.fchk with
                           JitFrontProlog.bind_rule / cut_rule
                           (bind_rule_sound, cut_rule_sound) -- DRAFT glue:
                           JitFrontProlog restates `rule`/`rule_sound`, so
                           this application may not typecheck as written.
     3. emit link    : JitNormStage0.judge_norm = NAccepted
                       (erase(norm) -> code via JitLowerCheck.check_fn;
                       judge_norm_sound; its FrontEndUnchecked marker is
                       exactly what links 1-2 are meant to replace, and is
                       NOT carried into a pipeline acceptance here)
   A definition validates only if all three links accept. Rejection, at any
   link, proves nothing (each underlying checker records the same). *)

From Stdlib Require Import List ZArith NArith PArith Bool String.
From Buri Require Import Observation KLSyntax KLValue KLSemantics KLPort
  JitBytecode JitProfile JitLowerRel JitLowerCheck JitLowerStage0
  JitNorm JitNormStage0 JitFrontCheck JitFrontD JitFrontSugar JitFrontShare
  JitFrontCopyFold JitFrontProlog JitFrontInline.
Import ListNotations.

Module JitPipelineJudge.
Import KLSyntax.KLSyntax JitLowerStage0.JitLowerStage0 JitNorm.JitNorm
  JitNormStage0.JitNormStage0.

(* DRAFT: sealed/D are parameters, not hypotheses. A real run must build D
   per definition with JitFrontD.D_of (over JitFrontD.rows_of) and discharge
   D_wf (JitFrontD.D_of_wf), share's HT/HP premises, and FrontHyps
   (JitFrontCheck.fchk_sound) before any acceptance means KRef. *)
Section Pipeline.
Variables (sealed : list name) (D : list (name * KLValue.KLValue.fundef)).

(* Link 2, the front disjunction. Fuels are the targets' sizes / a caller
   fuel: every checker named is sound at every fuel, so fuel only loses
   acceptances, never invents them. Signatures below follow the Section
   variables of their home files and may need reordering -- draft. *)
Definition front_any (fuel : nat) (ps : list name) (b_share e_norm : expr) : bool :=
  JitFrontSugar.chk_front D fuel ps b_share e_norm
  || JitFrontCopyFold.cf_chk D fuel ps b_share e_norm
  || JitFrontCopyFold.cc JitFrontCopyFold.no_hook D fuel [] ps b_share e_norm
  || JitFrontD.aeq [] b_share e_norm
  || JitFrontCheck.fchk [JitFrontProlog.bind_rule D; JitFrontProlog.cut_rule D]
       fuel ps b_share e_norm.

Inductive pverdict :=
  | PAccepted (f : name)
  | PRejectedShare (f : name)
  | PRejectedFront (f : name)
  | PRejectedEmit (f : name)
  | PUnparsed.

(* One definition. `share` is the .share tree, `norm` the .norm tree, as
   tokenized by tests/shen-jit/stage0_to_rocq.py (--share / --norm modes:
   readers only; Rocq decides). *)
Definition pipeline_judge (form share norm sbc : sx) : pverdict :=
  match KLSemantics.KLSemantics.parse [] (to_value form) with
  | Some (EDefun f ps b_src) =>
    match JitFrontShare.judge_share form share with
    | JitFrontShare.SAccepted _ =>
      match decode_entry norm with
      | Some (f', ps', n) =>
        if negb (KLSyntax.KLSyntax.text_eqb f f' && JitNormStage0.names_eqb ps ps')
        then PUnparsed
        else match erase ps n with
        | None => PRejectedFront f
        | Some e_norm =>
          if negb (front_any (S (JitFrontShare.esize e_norm)) ps
                     (* share body, recovered from the share tree *)
                     (match KLSemantics.KLSemantics.parse [] (to_value share) with
                      | Some (EDefun _ _ b) => b | _ => b_src end) e_norm)
          then PRejectedFront f
          else match judge_norm form norm sbc with
               | NAccepted _ _ _ _ _ => PAccepted f
               | _ => PRejectedEmit f end
        end
      | None => PUnparsed end
    | JitFrontShare.SRejected _ _ => PRejectedShare f
    | JitFrontShare.SUnparsed => PUnparsed
    end
  | _ => PUnparsed end.

Fixpoint pipeline_judge_all (fs ss ns cs : list sx) : list pverdict :=
  match fs, ss, ns, cs with
  | f :: fs, s :: ss, n :: ns, c :: cs =>
      pipeline_judge f s n c :: pipeline_judge_all fs ss ns cs
  | [], [], [], [] => []
  | _, _, _, _ => [PUnparsed] end.

(* The count is computed from the verdicts, never written down in advance.
   pipeline_validated fs ss ns cs = the first component of this tally,
   whatever it turns out to be when run. *)
Definition pipeline_tally (fs ss ns cs : list sx)
  : nat * nat * nat * nat * nat * list name :=
  fold_right (fun v acc => let '(a, rs, rf, re, u, names) := acc in
    match v with
    | PAccepted f => (S a, rs, rf, re, u, f :: names)
    | PRejectedShare _ => (a, S rs, rf, re, u, names)
    | PRejectedFront _ => (a, rs, S rf, re, u, names)
    | PRejectedEmit _ => (a, rs, rf, S re, u, names)
    | PUnparsed => (a, rs, rf, re, S u, names) end)
    (0, 0, 0, 0, 0, []) (pipeline_judge_all fs ss ns cs).

Definition pipeline_validated (fs ss ns cs : list sx) : nat :=
  let '(a, _, _, _, _, _) := pipeline_tally fs ss ns cs in a.

End Pipeline.

(* Would-be statement (NOT claimed, NOT a Theorem in this draft):
     pipeline_judge ... = PAccepted f ->
       exists ps b_src b_share n e c,
         source parses to (f, ps, b_src), share to (f, ps, b_share),
         erase ps n = Some e, code builds to c,
         KRef sealed D ps b_src b_share /\ KRef sealed D ps b_share e
         /\ CompFn c ps e
   under D_wf, share's HT/HP, and FrontHyps. Note it stops at two KRef links
   and CompFn: chaining them into one statement about running the source
   needs exactly the composition/transitivity work the front files record
   as open, so even a compiled version of this file must not paraphrase the
   tally as "the pipeline is proved". *)
End JitPipelineJudge.
