(* Exact formalization of shen-jit v0.23 src/runtime/core/value.shen0.
   Source SHA-256: 541b3fa32d0e8fa83b20038f65e2f72c51d586140ee8e09cd95e0a01c49cc814 *)
open HolKernel Parse boolLib bossLib;
open wordsTheory blastLib optionTheory listTheory stringTheory buriShen0CoreTheory buriShen0ParseTheory;

val _ = new_theory "buriShen0Value";

(* --- Constants from value.shen0 --- *)

(* (enum tag (object 1) special pair (proc 5) symbol header) *)
Definition TAG_OBJECT_def:
  TAG_OBJECT = (1w:word64)
End
Definition TAG_SPECIAL_def:
  TAG_SPECIAL = (2w:word64)
End
Definition TAG_PAIR_def:
  TAG_PAIR = (3w:word64)
End
Definition TAG_PROC_def:
  TAG_PROC = (5w:word64)
End
Definition TAG_SYMBOL_def:
  TAG_SYMBOL = (6w:word64)
End
Definition TAG_HEADER_def:
  TAG_HEADER = (7w:word64)
End

(* (enum vm (nil 2) (false 10) (true 18) (cleared 26) (forward 34) (none 42)) *)
Definition VM_NIL_def:
  VM_NIL = (2w:word64)
End
Definition VM_FALSE_def:
  VM_FALSE = (10w:word64)
End
Definition VM_TRUE_def:
  VM_TRUE = (18w:word64)
End
Definition VM_CLEARED_def:
  VM_CLEARED = (26w:word64)
End
Definition VM_FORWARD_def:
  VM_FORWARD = (34w:word64)
End
Definition VM_NONE_def:
  VM_NONE = (42w:word64)
End

(* (constant vm-pvar-tag 250)  (constant vm-shared 128) *)
Definition VM_PVAR_TAG_def:
  VM_PVAR_TAG = (250w:word64)
End
Definition VM_SHARED_def:
  VM_SHARED = (128w:word64)
End

(* (enum type (string 1) bytes symbol float vector closure foreign code
              exception stream pointer limit) *)
Definition T_STRING_def:
  T_STRING = (1w:word64)
End
Definition T_BYTES_def:
  T_BYTES = (2w:word64)
End
Definition T_SYMBOL_def:
  T_SYMBOL = (3w:word64)
End
Definition T_FLOAT_def:
  T_FLOAT = (4w:word64)
End
Definition T_VECTOR_def:
  T_VECTOR = (5w:word64)
End
Definition T_CLOSURE_def:
  T_CLOSURE = (6w:word64)
End
Definition T_FOREIGN_def:
  T_FOREIGN = (7w:word64)
End
Definition T_CODE_def:
  T_CODE = (8w:word64)
End
Definition T_EXCEPTION_def:
  T_EXCEPTION = (9w:word64)
End
Definition T_STREAM_def:
  T_STREAM = (10w:word64)
End
Definition T_POINTER_def:
  T_POINTER = (11w:word64)
End
Definition T_LIMIT_def:
  T_LIMIT = (12w:word64)
End

(* Object layouts *)
(* (layout sym words (name 1) hash cell words) *)
Definition SYM_NAME_def:
  SYM_NAME = (1w:word64)
End
Definition SYM_HASH_def:
  SYM_HASH = (2w:word64)
End
Definition SYM_CELL_def:
  SYM_CELL = (3w:word64)
End
Definition SYM_WORDS_def:
  SYM_WORDS = (4w:word64)
End

(* (enum float (value 1) words) *)
Definition FLOAT_VALUE_def:
  FLOAT_VALUE = (1w:word64)
End
Definition FLOAT_WORDS_def:
  FLOAT_WORDS = (2w:word64)
End

(* (enum proc (entry 1)) *)
Definition PROC_ENTRY_def:
  PROC_ENTRY = (1w:word64)
End

(* (enum clo (code 2) caps) *)
Definition CLO_CODE_def:
  CLO_CODE = (2w:word64)
End
Definition CLO_CAPS_def:
  CLO_CAPS = (3w:word64)
End

(* (enum foreign (desc 2) address words) *)
Definition FOREIGN_DESC_def:
  FOREIGN_DESC = (2w:word64)
End
Definition FOREIGN_ADDRESS_def:
  FOREIGN_ADDRESS = (3w:word64)
End
Definition FOREIGN_WORDS_def:
  FOREIGN_WORDS = (4w:word64)
End

(* (layout code words (native 1) arity frame cbase nconst ncode name bytecode inline words) *)
Definition CODE_NATIVE_def:
  CODE_NATIVE = (1w:word64)
End
Definition CODE_ARITY_def:
  CODE_ARITY = (2w:word64)
End
Definition CODE_FRAME_def:
  CODE_FRAME = (3w:word64)
End
Definition CODE_CBASE_def:
  CODE_CBASE = (4w:word64)
End
Definition CODE_NCONST_def:
  CODE_NCONST = (5w:word64)
End
Definition CODE_NCODE_def:
  CODE_NCODE = (6w:word64)
End
Definition CODE_NAME_def:
  CODE_NAME = (7w:word64)
End
Definition CODE_BYTECODE_def:
  CODE_BYTECODE = (8w:word64)
End
Definition CODE_INLINE_def:
  CODE_INLINE = (9w:word64)
End
Definition CODE_WORDS_def:
  CODE_WORDS = (10w:word64)
End

(* (enum exc (message 1) value words) *)
Definition EXC_MESSAGE_def:
  EXC_MESSAGE = (1w:word64)
End
Definition EXC_VALUE_def:
  EXC_VALUE = (2w:word64)
End
Definition EXC_WORDS_def:
  EXC_WORDS = (3w:word64)
End

(* (enum stream (flags 1) handle words) *)
Definition STREAM_FLAGS_def:
  STREAM_FLAGS = (1w:word64)
End
Definition STREAM_HANDLE_def:
  STREAM_HANDLE = (2w:word64)
End
Definition STREAM_WORDS_def:
  STREAM_WORDS = (3w:word64)
End

(* (enum pointer (kind 1) owner address length words) *)
Definition POINTER_KIND_def:
  POINTER_KIND = (1w:word64)
End
Definition POINTER_OWNER_def:
  POINTER_OWNER = (2w:word64)
End
Definition POINTER_ADDRESS_def:
  POINTER_ADDRESS = (3w:word64)
End
Definition POINTER_LENGTH_def:
  POINTER_LENGTH = (4w:word64)
End
Definition POINTER_WORDS_def:
  POINTER_WORDS = (5w:word64)
End

(* --- Closed-form HOL4 functions matching value.shen0 --- *)

Definition vtag_def:
  vtag (x:word64) = x && 7w
End

Definition vptr_def:
  vptr (x:word64) = (x >>> 3) << 3
End

Definition vis_pointer_def:
  vis_pointer (x:word64) =
    let t = vtag x in
      t = TAG_OBJECT ∨ t = TAG_PAIR ∨ t = TAG_PROC ∨ t = TAG_SYMBOL
End

Definition vis_fix_def:
  vis_fix (x:word64) = ((x && 3w) = 0w)
End

Definition vfix_def:
  vfix (n:word64) = n << 2
End

Definition vfixval_def:
  vfixval (x:word64) = x >> 2
End

Definition vheader_def:
  vheader (t:word64) (n:word64) = (n << 8) || ((t << 3) || TAG_HEADER)
End

Definition vis_header_def:
  vis_header (h:word64) = ((h && 7w) = TAG_HEADER)
End

Definition vtype_def:
  vtype (h:word64) = (h >>> 3) && 15w
End

Definition vsize_def:
  vsize (h:word64) = h >>> 8
End

Definition vextent_def:
  vextent (t:word64) (n:word64) =
    if t = T_STRING ∨ t = T_BYTES then
      (if n = 0w then 2w else 1w + ((n + 7w) >>> 3))
    else if t = T_SYMBOL then SYM_WORDS
    else if t = T_FLOAT then FLOAT_WORDS
    else if t = T_VECTOR then (if n = 0w then 2w else 1w + n)
    else if t = T_CLOSURE then CLO_CAPS + n
    else if t = T_FOREIGN then FOREIGN_WORDS
    else if t = T_CODE then CODE_WORDS
    else if t = T_EXCEPTION then EXC_WORDS
    else if t = T_STREAM then STREAM_WORDS
    else if t = T_POINTER then POINTER_WORDS
    else 0w
End

Definition vwords_def:
  vwords (h:word64) = if vis_header h then vextent (vtype h) (vsize h) else 2w
End

Definition vfirst_def:
  vfirst (h:word64) =
    if vis_header h then
      let t = vtype h in
        if t = T_CLOSURE then CLO_CODE
        else if t = T_FOREIGN then FOREIGN_DESC
        else if t = T_CODE then CODE_NAME
        else 1w
    else 0w
End

Definition vcount_def:
  vcount (h:word64) =
    if vis_header h then
      let t = vtype h in
        if t = T_SYMBOL ∨ t = T_FOREIGN then 1w
        else if t = T_VECTOR then vsize h
        else if t = T_CLOSURE then 1w + vsize h
        else if t = T_CODE then 3w
        else if t = T_EXCEPTION ∨ t = T_POINTER then 2w
        else 0w
    else 2w
End

(* --- Exact Shen/0 AST definitions in value_prog --- *)

Definition value_prog_def:
  value_prog : s0_prog = [
    ("tag", ["X"],
      S0BitAnd (S0Var "X") (S0LitW 7w));

    ("ptr", ["X"],
      S0Shl (S0Shr (S0Var "X") 3) 3);

    ("pointer?", ["X"],
      S0Let "T" (S0Call "tag" [S0Var "X"])
        (S0Or (S0Eq (S0Var "T") (S0LitW TAG_OBJECT))
          (S0Or (S0Eq (S0Var "T") (S0LitW TAG_PAIR))
            (S0Or (S0Eq (S0Var "T") (S0LitW TAG_PROC))
                  (S0Eq (S0Var "T") (S0LitW TAG_SYMBOL))))));

    ("fix?", ["X"],
      S0Eq (S0BitAnd (S0Var "X") (S0LitW 3w)) (S0LitW 0w));

    ("fix", ["N"],
      S0Shl (S0Var "N") 2);

    ("fixval", ["X"],
      S0Ashr (S0Var "X") 2);

    ("header", ["T"; "N"],
      S0BitOr (S0Shl (S0Var "N") 8)
              (S0BitOr (S0Shl (S0Var "T") 3) (S0LitW TAG_HEADER)));

    ("header?", ["H"],
      S0Eq (S0BitAnd (S0Var "H") (S0LitW 7w)) (S0LitW TAG_HEADER));

    ("type", ["H"],
      S0BitAnd (S0Shr (S0Var "H") 3) (S0LitW 15w));

    ("size", ["H"],
      S0Shr (S0Var "H") 8);

    ("words", ["H"],
      S0If (S0Call "header?" [S0Var "H"])
           (S0Call "extent" [S0Call "type" [S0Var "H"]; S0Call "size" [S0Var "H"]])
           (S0LitW 2w));

    ("extent", ["T"; "N"],
      S0JumpTable (S0Var "T")
        [([T_STRING; T_BYTES],
            S0If (S0Eq (S0Var "N") (S0LitW 0w))
                 (S0LitW 2w)
                 (S0WrapAdd (S0LitW 1w) (S0Shr (S0WrapAdd (S0Var "N") (S0LitW 7w)) 3)));
         ([T_SYMBOL], S0LitW SYM_WORDS);
         ([T_FLOAT], S0LitW FLOAT_WORDS);
         ([T_VECTOR],
            S0If (S0Eq (S0Var "N") (S0LitW 0w))
                 (S0LitW 2w)
                 (S0WrapAdd (S0LitW 1w) (S0Var "N")));
         ([T_CLOSURE], S0WrapAdd (S0LitW CLO_CAPS) (S0Var "N"));
         ([T_FOREIGN], S0LitW FOREIGN_WORDS);
         ([T_CODE], S0LitW CODE_WORDS);
         ([T_EXCEPTION], S0LitW EXC_WORDS);
         ([T_STREAM], S0LitW STREAM_WORDS);
         ([T_POINTER], S0LitW POINTER_WORDS)]
        (S0LitW 0w));

    ("first", ["H"],
      S0If (S0Call "header?" [S0Var "H"])
           (S0JumpTable (S0Call "type" [S0Var "H"])
             [([T_CLOSURE], S0LitW CLO_CODE);
              ([T_FOREIGN], S0LitW FOREIGN_DESC);
              ([T_CODE], S0LitW CODE_NAME)]
             (S0LitW 1w))
           (S0LitW 0w));

    ("count", ["H"],
      S0If (S0Call "header?" [S0Var "H"])
           (S0JumpTable (S0Call "type" [S0Var "H"])
             [([T_SYMBOL; T_FOREIGN], S0LitW 1w);
              ([T_VECTOR], S0Call "size" [S0Var "H"]);
              ([T_CLOSURE], S0WrapAdd (S0LitW 1w) (S0Call "size" [S0Var "H"]));
              ([T_CODE], S0LitW 3w);
              ([T_EXCEPTION; T_POINTER], S0LitW 2w)]
             (S0LitW 0w))
           (S0LitW 2w))
  ]
End

(* --- Evaluator correspondence for all 14 functions --- *)

val eval_rw =
  [value_prog_def, s0_eval_def, s0_lookup_def, s0_lookup_fn_def,
   s0_bind_params_def, s0_select_arm_def];

Theorem eval_tag:
  ∀x. s0_eval 1 value_prog [] (S0Call "tag" [S0LitW x]) = SOME (S0Word (vtag x))
Proof
  simp (eval_rw @ [vtag_def])
QED

Theorem eval_ptr:
  ∀x. s0_eval 1 value_prog [] (S0Call "ptr" [S0LitW x]) = SOME (S0Word (vptr x))
Proof
  simp (eval_rw @ [vptr_def])
QED

Theorem eval_pointerp:
  ∀x. s0_eval 2 value_prog [] (S0Call "pointer?" [S0LitW x]) = SOME (S0Bool (vis_pointer x))
Proof
  rw (eval_rw @ [vis_pointer_def, vtag_def,
                 TAG_OBJECT_def, TAG_PAIR_def, TAG_PROC_def, TAG_SYMBOL_def]) >>
  simp[]
QED

Theorem eval_fixp:
  ∀x. s0_eval 1 value_prog [] (S0Call "fix?" [S0LitW x]) = SOME (S0Bool (vis_fix x))
Proof
  simp (eval_rw @ [vis_fix_def])
QED

Theorem eval_fix:
  ∀n. s0_eval 1 value_prog [] (S0Call "fix" [S0LitW n]) = SOME (S0Word (vfix n))
Proof
  simp (eval_rw @ [vfix_def])
QED

Theorem eval_fixval:
  ∀x. s0_eval 1 value_prog [] (S0Call "fixval" [S0LitW x]) = SOME (S0Word (vfixval x))
Proof
  simp (eval_rw @ [vfixval_def])
QED

Theorem eval_header:
  ∀t n. s0_eval 1 value_prog [] (S0Call "header" [S0LitW t; S0LitW n]) = SOME (S0Word (vheader t n))
Proof
  simp (eval_rw @ [vheader_def])
QED

Theorem eval_headerp:
  ∀h. s0_eval 1 value_prog [] (S0Call "header?" [S0LitW h]) = SOME (S0Bool (vis_header h))
Proof
  simp (eval_rw @ [vis_header_def])
QED

Theorem eval_type:
  ∀h. s0_eval 1 value_prog [] (S0Call "type" [S0LitW h]) = SOME (S0Word (vtype h))
Proof
  simp (eval_rw @ [vtype_def])
QED

Theorem eval_size:
  ∀h. s0_eval 1 value_prog [] (S0Call "size" [S0LitW h]) = SOME (S0Word (vsize h))
Proof
  simp (eval_rw @ [vsize_def])
QED

Theorem eval_extent:
  ∀t n. s0_eval 1 value_prog [] (S0Call "extent" [S0LitW t; S0LitW n]) = SOME (S0Word (vextent t n))
Proof
  rw (eval_rw @ [vextent_def,
                 T_STRING_def, T_BYTES_def, T_SYMBOL_def, T_FLOAT_def,
                 T_VECTOR_def, T_CLOSURE_def, T_FOREIGN_def, T_CODE_def,
                 T_EXCEPTION_def, T_STREAM_def, T_POINTER_def]) >>
  gs[]
QED

Theorem eval_words:
  ∀h. s0_eval 3 value_prog [] (S0Call "words" [S0LitW h]) = SOME (S0Word (vwords h))
Proof
  rw (eval_rw @ [vwords_def, vis_header_def, vtype_def, vsize_def, vextent_def,
                 T_STRING_def, T_BYTES_def, T_SYMBOL_def, T_FLOAT_def,
                 T_VECTOR_def, T_CLOSURE_def, T_FOREIGN_def, T_CODE_def,
                 T_EXCEPTION_def, T_STREAM_def, T_POINTER_def]) >>
  gs[]
QED

Theorem eval_first:
  ∀h. s0_eval 2 value_prog [] (S0Call "first" [S0LitW h]) = SOME (S0Word (vfirst h))
Proof
  rw (eval_rw @ [vfirst_def, vis_header_def, vtype_def,
                 T_CLOSURE_def, T_FOREIGN_def, T_CODE_def]) >>
  gs[]
QED

Theorem eval_count:
  ∀h. s0_eval 2 value_prog [] (S0Call "count" [S0LitW h]) = SOME (S0Word (vcount h))
Proof
  rw (eval_rw @ [vcount_def, vis_header_def, vtype_def, vsize_def,
                 T_SYMBOL_def, T_FOREIGN_def, T_VECTOR_def, T_CLOSURE_def,
                 T_CODE_def, T_EXCEPTION_def, T_POINTER_def]) >>
  gs[]
QED

(* --- Universal word64 layout and GC-slot invariants --- *)

val layout_rws =
  [vtag_def, vptr_def, vis_pointer_def, vis_fix_def, vfix_def, vfixval_def,
   vheader_def, vis_header_def, vtype_def, vsize_def, vextent_def,
   vwords_def, vfirst_def, vcount_def,
   TAG_OBJECT_def, TAG_SPECIAL_def, TAG_PAIR_def, TAG_PROC_def,
   TAG_SYMBOL_def, TAG_HEADER_def,
   T_STRING_def, T_BYTES_def, T_SYMBOL_def, T_FLOAT_def,
   T_VECTOR_def, T_CLOSURE_def, T_FOREIGN_def, T_CODE_def,
   T_EXCEPTION_def, T_STREAM_def, T_POINTER_def, T_LIMIT_def,
   SYM_WORDS_def, FLOAT_WORDS_def, CLO_CODE_def, CLO_CAPS_def,
   FOREIGN_DESC_def, FOREIGN_WORDS_def, CODE_NAME_def, CODE_WORDS_def,
   EXC_WORDS_def, STREAM_WORDS_def, POINTER_WORDS_def];

Theorem fix_is_fix:
  ∀n:word64. vis_fix (vfix n)
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem fix_not_pointer:
  ∀n:word64. ¬vis_pointer (vfix n)
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem fix_not_header:
  ∀n:word64. ¬vis_header (vfix n)
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem fixval_fix:
  ∀n:word64.
    ((63 >< 61) n = (0w:word3) ∨ (63 >< 61) n = (7w:word3)) ⇒
    vfixval (vfix n) = n
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem fix_fits_iff:
  ∀n:word64.
    ((63 >< 61) n = (0w:word3) ∨ (63 >< 61) n = (7w:word3)) ⇔
    -(1w << 61) <= n ∧ n < (1w << 61)
Proof
  BBLAST_TAC
QED

Theorem header_is_header:
  ∀t n:word64. vis_header (vheader t n)
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem header_not_pointer:
  ∀t n:word64. ¬vis_pointer (vheader t n)
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem header_not_fix:
  ∀t n:word64. ¬vis_fix (vheader t n)
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem type_header:
  ∀t n:word64. t <+ 16w ⇒ vtype (vheader t n) = t
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem size_header:
  ∀t n:word64. t <+ 32w ∧ n <+ (1w << 56) ⇒ vsize (vheader t n) = n
Proof
  rpt strip_tac >>
  simp[vsize_def, vheader_def, TAG_HEADER_def] >>
  ‘(t << 3) >>> 8 = 0w’ by
    (qpat_x_assum ‘t <+ 32w’ mp_tac >> BBLAST_TAC) >>
  ‘(n << 8) >>> 8 = n’ by
    (qpat_x_assum ‘n <+ _’ mp_tac >> BBLAST_TAC) >>
  ‘∀a b:word64. (a || b) >>> 8 = (a >>> 8) || (b >>> 8)’ by BBLAST_TAC >>
  simp[]
QED

Theorem ptr_aligned:
  ∀x:word64. (vptr x && 7w) = 0w
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem ptr_idem:
  ∀x:word64. vptr (vptr x) = vptr x
Proof
  simp layout_rws >> BBLAST_TAC
QED

Theorem type_cases_1_11:
  ∀t:word64.
    1w <=+ t ∧ t <+ 12w ⇒
    t = 1w ∨ t = 2w ∨ t = 3w ∨ t = 4w ∨ t = 5w ∨
    t = 6w ∨ t = 7w ∨ t = 8w ∨ t = 9w ∨ t = 10w ∨ t = 11w
Proof
  simp[WORD_LO, WORD_LS] >> rpt strip_tac >>
  ‘w2n t < 12 ∧ 1 ≤ w2n t’ by simp[] >>
  ‘w2n t = 1 ∨ w2n t = 2 ∨ w2n t = 3 ∨ w2n t = 4 ∨ w2n t = 5 ∨
   w2n t = 6 ∨ w2n t = 7 ∨ w2n t = 8 ∨ w2n t = 9 ∨ w2n t = 10 ∨ w2n t = 11’
    by decide_tac >>
  metis_tac[n2w_w2n]
QED

Theorem str_extent_ge_2:
  ∀n:word64. n ≠ 0w ∧ n <+ (1w << 55) ⇒ 2w <=+ (n + 7w) >>> 3 + 1w
Proof
  rpt strip_tac >>
  ‘w2n n ≠ 0 ∧ w2n n < 36028797018963968’ by
    (fs[WORD_LO, w2n_eq_0] >> simp[]) >>
  ‘w2n (n + 7w) = w2n n + 7’ by
    (simp[word_add_def, w2n_n2w, dimword_64] >> decide_tac) >>
  ‘w2n ((n + 7w) >>> 3) = (w2n n + 7) DIV 8’ by
    simp[w2n_lsr] >>
  ‘1 ≤ (w2n n + 7) DIV 8 ∧ (w2n n + 7) DIV 8 < 4503599627370497’ by
    (conj_tac
     >- (simp[arithmeticTheory.X_LE_DIV] >> decide_tac)
     >- (simp[arithmeticTheory.DIV_LT_X] >> decide_tac)) >>
  simp[WORD_LS, word_add_def, w2n_n2w, dimword_64] >> decide_tac
QED

Theorem vec_extent_ge_2:
  ∀n:word64. n ≠ 0w ∧ n <+ (1w << 55) ⇒ 2w <=+ n + 1w
Proof
  rpt strip_tac >>
  ‘w2n n ≠ 0 ∧ w2n n < 36028797018963968’ by
    (fs[WORD_LO, w2n_eq_0] >> simp[]) >>
  simp[WORD_LS, word_add_def, w2n_n2w, dimword_64] >> decide_tac
QED

Theorem clo_extent_ge_2:
  ∀n:word64. n <+ (1w << 55) ⇒ 2w <=+ n + 3w
Proof
  rpt strip_tac >>
  ‘w2n n < 36028797018963968’ by
    (fs[WORD_LO] >> simp[]) >>
  simp[WORD_LS, word_add_def, w2n_n2w, dimword_64] >> decide_tac
QED

Theorem words_ge_2:
  ∀t n:word64.
    1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒
    2w <=+ vwords (vheader t n)
Proof
  rpt strip_tac >>
  ‘t <+ 16w ∧ t <+ 32w ∧ n <+ (1w << 56)’ by
    (rpt (pop_assum mp_tac) >> simp[WORD_LO, WORD_LS] >> decide_tac) >>
  simp[vwords_def, header_is_header, type_header, size_header] >>
  drule_all type_cases_1_11 >> strip_tac >> gvs[] >>
  simp layout_rws >>
  rw[str_extent_ge_2, vec_extent_ge_2, clo_extent_ge_2]
QED

Theorem managed_slots_in_bounds:
  ∀t n:word64.
    1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒
    vfirst (vheader t n) + vcount (vheader t n) <=+ vwords (vheader t n)
Proof
  rpt strip_tac >>
  ‘t <+ 16w ∧ t <+ 32w ∧ n <+ (1w << 56)’ by
    (rpt (pop_assum mp_tac) >> simp[WORD_LO, WORD_LS] >> decide_tac) >>
  simp[vfirst_def, vcount_def, vwords_def, header_is_header, type_header, size_header] >>
  drule_all type_cases_1_11 >> strip_tac >> gvs[] >>
  simp layout_rws >>
  rw[WORD_ADD_ASSOC] >>
  ‘2w <=+ (n + 7w) >>> 3 + 1w’ by simp[str_extent_ge_2] >>
  fs[WORD_LS] >> decide_tac
QED

Theorem pair_slots_in_bounds:
  ∀h:word64.
    ¬vis_header h ⇒
    vwords h = 2w ∧ vfirst h = 0w ∧ vcount h = 2w ∧
    vfirst h + vcount h <=+ vwords h
Proof
  simp layout_rws >> BBLAST_TAC
QED

(* --- Shared-header invariants (bit 7 = VM_SHARED = 128w) --- *)

Theorem header_shared_is_header:
  ∀t n:word64. vis_header (vheader t n || VM_SHARED)
Proof
  simp (VM_SHARED_def :: layout_rws) >> BBLAST_TAC
QED

Theorem header_shared_not_pointer:
  ∀t n:word64. ¬vis_pointer (vheader t n || VM_SHARED)
Proof
  simp (VM_SHARED_def :: layout_rws) >> BBLAST_TAC
QED

Theorem header_shared_not_fix:
  ∀t n:word64. ¬vis_fix (vheader t n || VM_SHARED)
Proof
  simp (VM_SHARED_def :: layout_rws) >> BBLAST_TAC
QED

Theorem type_header_shared:
  ∀t n:word64. t <+ 16w ⇒ vtype (vheader t n || VM_SHARED) = t
Proof
  simp (VM_SHARED_def :: layout_rws) >> BBLAST_TAC
QED

Theorem size_header_shared:
  ∀t n:word64. t <+ 32w ∧ n <+ (1w << 56) ⇒ vsize (vheader t n || VM_SHARED) = n
Proof
  rpt strip_tac >>
  simp[vsize_def, vheader_def, TAG_HEADER_def, VM_SHARED_def] >>
  ‘(t << 3) >>> 8 = 0w’ by
    (qpat_x_assum ‘t <+ 32w’ mp_tac >> BBLAST_TAC) >>
  ‘(n << 8) >>> 8 = n’ by
    (qpat_x_assum ‘n <+ _’ mp_tac >> BBLAST_TAC) >>
  ‘∀a b:word64. (a || b) >>> 8 = (a >>> 8) || (b >>> 8)’ by BBLAST_TAC >>
  simp[]
QED

Theorem words_ge_2_shared:
  ∀t n:word64.
    1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒
    2w <=+ vwords (vheader t n || VM_SHARED)
Proof
  rpt strip_tac >>
  ‘t <+ 16w ∧ t <+ 32w ∧ n <+ (1w << 56)’ by
    (rpt (pop_assum mp_tac) >> simp[WORD_LO, WORD_LS] >> decide_tac) >>
  simp[vwords_def, header_shared_is_header, type_header_shared, size_header_shared] >>
  ‘vwords (vheader t n) = vextent t n’ by
    simp[vwords_def, header_is_header, type_header, size_header] >>
  metis_tac[words_ge_2]
QED

Theorem managed_slots_in_bounds_shared:
  ∀t n:word64.
    1w <=+ t ∧ t <+ 12w ∧ n <+ (1w << 55) ⇒
    vfirst (vheader t n || VM_SHARED) + vcount (vheader t n || VM_SHARED) <=+
    vwords (vheader t n || VM_SHARED)
Proof
  rpt strip_tac >>
  ‘t <+ 16w ∧ t <+ 32w ∧ n <+ (1w << 56)’ by
    (rpt (pop_assum mp_tac) >> simp[WORD_LO, WORD_LS] >> decide_tac) >>
  ‘vfirst (vheader t n || VM_SHARED) = vfirst (vheader t n) ∧
   vcount (vheader t n || VM_SHARED) = vcount (vheader t n) ∧
   vwords (vheader t n || VM_SHARED) = vwords (vheader t n)’ by
    simp[vfirst_def, vcount_def, vwords_def,
         header_shared_is_header, type_header_shared, size_header_shared,
         header_is_header, type_header, size_header] >>
  metis_tac[managed_slots_in_bounds]
QED

(* --- Exact verbatim v0.23 src/runtime/core/value.shen0 (lines 25-98) --- *)

Definition value_const_table_def:
  value_const_table : s0_const_table = [
    ("tag.object",     TAG_OBJECT);
    ("tag.pair",       TAG_PAIR);
    ("tag.proc",       TAG_PROC);
    ("tag.symbol",     TAG_SYMBOL);
    ("tag.header",     TAG_HEADER);
    ("type.string",    T_STRING);
    ("type.bytes",     T_BYTES);
    ("type.symbol",    T_SYMBOL);
    ("type.float",     T_FLOAT);
    ("type.vector",    T_VECTOR);
    ("type.closure",   T_CLOSURE);
    ("type.foreign",   T_FOREIGN);
    ("type.code",      T_CODE);
    ("type.exception", T_EXCEPTION);
    ("type.stream",    T_STREAM);
    ("type.pointer",   T_POINTER);
    ("sym.words",      SYM_WORDS);
    ("float.words",    FLOAT_WORDS);
    ("clo.code",       CLO_CODE);
    ("clo.caps",       CLO_CAPS);
    ("foreign.desc",   FOREIGN_DESC);
    ("foreign.words",  FOREIGN_WORDS);
    ("code.name",      CODE_NAME);
    ("code.words",     CODE_WORDS);
    ("exc.words",      EXC_WORDS);
    ("stream.words",   STREAM_WORDS);
    ("pointer.words",  POINTER_WORDS)
  ]
End

Definition value_src_def:
  value_src : string =
    "(define tag {value --> usize}\n" ++
    "  X -> (bit-and X 7))\n" ++
    "\n" ++
    "(define ptr {value --> value}\n" ++
    "  X -> (shl (shr X 3) 3))\n" ++
    "\n" ++
    "(define pointer? {value --> boolean}\n" ++
    "  X -> (let T (tag X)\n" ++
    "         (or (= T #tag.object) (= T #tag.pair) (= T #tag.proc) (= T #tag.symbol))))\n" ++
    "\n" ++
    "(define fix? {value --> boolean}\n" ++
    "  X -> (= (bit-and X 3) 0))\n" ++
    "\n" ++
    "\\\\ The caller checks the signed 62-bit range before encoding.\n" ++
    "(define fix {i64 --> usize}\n" ++
    "  N -> (shl (usize.bits-i64 N) 2))\n" ++
    "\n" ++
    "(define fixval {usize --> i64}\n" ++
    "  X -> (i64.shr (i64.bits-usize X) 2))\n" ++
    "\n" ++
    "\\\\ Size occupies the upper 56 bits. Bit 7 marks shared vectors and buffers.\n" ++
    "(define header {usize --> usize --> usize}\n" ++
    "  T N -> (bit-or (shl N 8) (bit-or (shl T 3) #tag.header)))\n" ++
    "\n" ++
    "(define header? {usize --> boolean}\n" ++
    "  H -> (= (bit-and H 7) #tag.header))\n" ++
    "\n" ++
    "(define type {usize --> usize}\n" ++
    "  H -> (bit-and (shr H 3) 15))\n" ++
    "\n" ++
    "(define size {usize --> usize}\n" ++
    "  H -> (shr H 8))\n" ++
    "\n" ++
    "\\\\ At an object boundary a non-header is the head of a pair. Every\n" ++
    "\\\\ object has room for a forwarding marker and its new address.\n" ++
    "(define words {usize --> usize}\n" ++
    "  H -> (if (header? H) (extent (type H) (size H)) 2))\n" ++
    "\n" ++
    "(define extent {usize --> usize --> usize}\n" ++
    "  T N ->\n" ++
    "    (jump-table T\n" ++
    "      K -> (if (= N 0) 2 (wrap+ 1 (shr (wrap+ N 7) 3)))\n" ++
    "        where (one-of K #type.string #type.bytes)\n" ++
    "      #type.symbol -> #sym.words\n" ++
    "      #type.float -> #float.words\n" ++
    "      #type.vector -> (if (= N 0) 2 (wrap+ 1 N))\n" ++
    "      #type.closure -> (wrap+ #clo.caps N)\n" ++
    "      #type.foreign -> #foreign.words\n" ++
    "      #type.code -> #code.words\n" ++
    "      #type.exception -> #exc.words\n" ++
    "      #type.stream -> #stream.words\n" ++
    "      #type.pointer -> #pointer.words\n" ++
    "      _ -> 0))\n" ++
    "\n" ++
    "\\\\ Only this consecutive run of words contains managed values.\n" ++
    "(define first {usize --> usize}\n" ++
    "  H -> (if (header? H)\n" ++
    "           (jump-table (type H)\n" ++
    "             #type.closure -> #clo.code\n" ++
    "             #type.foreign -> #foreign.desc\n" ++
    "             #type.code -> #code.name\n" ++
    "             _ -> 1)\n" ++
    "           0))\n" ++
    "\n" ++
    "(define count {usize --> usize}\n" ++
    "  H -> (if (header? H)\n" ++
    "           (jump-table (type H)\n" ++
    "             T -> 1 where (one-of T #type.symbol #type.foreign)\n" ++
    "             #type.vector -> (size H)\n" ++
    "             #type.closure -> (wrap+ 1 (size H))\n" ++
    "             #type.code -> 3\n" ++
    "             T -> 2 where (one-of T #type.exception #type.pointer)\n" ++
    "             _ -> 0)\n" ++
    "           2))\n"
End

Theorem value_src_parses_to_value_prog:
  s0_parse_prog value_const_table value_src = SOME value_prog
Proof
  EVAL_TAC
QED

val _ = export_theory ();
