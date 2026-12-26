(* Core 64-bit word/expression semantics for Shen/0 (shen-jit v0.23). *)
open HolKernel Parse boolLib bossLib;
open wordsTheory optionTheory listTheory stringTheory arithmeticTheory;

val _ = new_theory "buriShen0Core";

(* Runtime values in the pure word/boolean core of Shen/0. *)
Datatype:
  s0_val = S0Word word64 | S0Bool bool
End

(* Expression AST covering the operations used by src/runtime/core/value.shen0.
   S0Shr models logical shift right (Shen/0 `shr` on usize);
   S0Ashr models arithmetic shift right (Shen/0 `i64.shr` on i64).
   S0JumpTable models `jump-table` with `one-of` key-list arms and default. *)
Datatype:
  s0_expr =
    S0LitW word64
  | S0LitB bool
  | S0Var string
  | S0BitAnd s0_expr s0_expr
  | S0BitOr s0_expr s0_expr
  | S0Shl s0_expr num
  | S0Shr s0_expr num
  | S0Ashr s0_expr num
  | S0WrapAdd s0_expr s0_expr
  | S0Eq s0_expr s0_expr
  | S0Or s0_expr s0_expr
  | S0If s0_expr s0_expr s0_expr
  | S0Let string s0_expr s0_expr
  | S0Call string (s0_expr list)
  | S0JumpTable s0_expr ((word64 list # s0_expr) list) s0_expr
End

(* A Shen/0 function definition: name, parameter list, body. *)
Type s0_def = “:string # string list # s0_expr”;
Type s0_prog = “:s0_def list”;
Type s0_env = “:(string # s0_val) list”;

Definition s0_lookup_def:
  s0_lookup (x:string) [] = NONE ∧
  s0_lookup x ((k, v)::rest) = if k = x then SOME v else s0_lookup x rest
End

Definition s0_lookup_fn_def:
  s0_lookup_fn (f:string) [] = NONE ∧
  s0_lookup_fn f ((name, params, body)::rest) =
    if name = f then SOME (params, body) else s0_lookup_fn f rest
End

Definition s0_bind_params_def:
  s0_bind_params [] [] = SOME [] ∧
  s0_bind_params (p::ps) (v::vs) =
    (case s0_bind_params ps vs of
       NONE => NONE
     | SOME rest => SOME ((p, v)::rest)) ∧
  s0_bind_params _ _ = NONE
End

Definition s0_select_arm_def:
  s0_select_arm (k:word64) [] dflt = dflt ∧
  s0_select_arm k ((ks, body)::arms) dflt =
    if MEM k ks then body else s0_select_arm k arms dflt
End

Theorem s0_select_arm_size:
  ∀k arms dflt. s0_expr_size (s0_select_arm k arms dflt) ≤ s0_expr1_size arms + s0_expr_size dflt
Proof
  Induct_on ‘arms’ >> simp[s0_select_arm_def, fetch "-" "s0_expr_size_def"] >>
  Cases >> rw[s0_select_arm_def, fetch "-" "s0_expr_size_def"] >>
  first_x_assum (qspecl_then [‘k’, ‘dflt’] assume_tac) >> decide_tac
QED

(* Fuel-clocked big-step evaluator.
   Fuel is decremented on S0Call; all other constructs preserve fuel. *)
Definition s0_eval_def:
  s0_eval (f:num) (p:s0_prog) (env:s0_env) (S0LitW w) = SOME (S0Word w) ∧
  s0_eval f p env (S0LitB b) = SOME (S0Bool b) ∧
  s0_eval f p env (S0Var x) = s0_lookup x env ∧
  s0_eval f p env (S0BitAnd e1 e2) =
    (case (s0_eval f p env e1, s0_eval f p env e2) of
       (SOME (S0Word w1), SOME (S0Word w2)) => SOME (S0Word (w1 && w2))
     | _ => NONE) ∧
  s0_eval f p env (S0BitOr e1 e2) =
    (case (s0_eval f p env e1, s0_eval f p env e2) of
       (SOME (S0Word w1), SOME (S0Word w2)) => SOME (S0Word (w1 || w2))
     | _ => NONE) ∧
  s0_eval f p env (S0Shl e n) =
    (case s0_eval f p env e of
       SOME (S0Word w) => SOME (S0Word (w << n))
     | _ => NONE) ∧
  s0_eval f p env (S0Shr e n) =
    (case s0_eval f p env e of
       SOME (S0Word w) => SOME (S0Word (w >>> n))
     | _ => NONE) ∧
  s0_eval f p env (S0Ashr e n) =
    (case s0_eval f p env e of
       SOME (S0Word w) => SOME (S0Word (w >> n))
     | _ => NONE) ∧
  s0_eval f p env (S0WrapAdd e1 e2) =
    (case (s0_eval f p env e1, s0_eval f p env e2) of
       (SOME (S0Word w1), SOME (S0Word w2)) => SOME (S0Word (w1 + w2))
     | _ => NONE) ∧
  s0_eval f p env (S0Eq e1 e2) =
    (case (s0_eval f p env e1, s0_eval f p env e2) of
       (SOME (S0Word w1), SOME (S0Word w2)) => SOME (S0Bool (w1 = w2))
     | (SOME (S0Bool b1), SOME (S0Bool b2)) => SOME (S0Bool (b1 = b2))
     | _ => NONE) ∧
  s0_eval f p env (S0Or e1 e2) =
    (case s0_eval f p env e1 of
       SOME (S0Bool T) => SOME (S0Bool T)
     | SOME (S0Bool F) =>
         (case s0_eval f p env e2 of
            SOME (S0Bool b) => SOME (S0Bool b)
          | _ => NONE)
     | _ => NONE) ∧
  s0_eval f p env (S0If c t e) =
    (case s0_eval f p env c of
       SOME (S0Bool T) => s0_eval f p env t
     | SOME (S0Bool F) => s0_eval f p env e
     | _ => NONE) ∧
  s0_eval f p env (S0Let x e1 e2) =
    (case s0_eval f p env e1 of
       SOME v => s0_eval f p ((x, v)::env) e2
     | NONE => NONE) ∧
  s0_eval f p env (S0Call fn args) =
    (if f = 0 then NONE
     else
       case (s0_lookup_fn fn p, s0_eval_list f p env args) of
         (SOME (params, body), SOME vals) =>
           (case s0_bind_params params vals of
              SOME call_env => s0_eval (f - 1) p call_env body
            | NONE => NONE)
       | _ => NONE) ∧
  s0_eval f p env (S0JumpTable scrut arms dflt) =
    (case s0_eval f p env scrut of
       SOME (S0Word k) => s0_eval f p env (s0_select_arm k arms dflt)
     | _ => NONE) ∧
  s0_eval_list f p env [] = SOME [] ∧
  s0_eval_list f p env (e::es) =
    (case (s0_eval f p env e, s0_eval_list f p env es) of
       (SOME v, SOME vs) => SOME (v::vs)
     | _ => NONE)
Termination
  WF_REL_TAC ‘inv_image ($< LEX $<)
    (λx. case x of
           INL (f, _, _, e) => (f, s0_expr_size e)
         | INR (f, _, _, es) => (f, s0_expr3_size es))’ >>
  rpt strip_tac >> simp[fetch "-" "s0_expr_size_def"] >>
  qspecl_then [‘k’, ‘arms’, ‘dflt’] assume_tac s0_select_arm_size >>
  decide_tac
End

(* Mutual fuel monotonicity proved by strong induction on s0_eval_ind. *)
Theorem s0_eval_mono_mut:
  (∀f p env e v f2. s0_eval f p env e = SOME v ∧ f ≤ f2 ⇒ s0_eval f2 p env e = SOME v) ∧
  (∀f p env es vs f2. s0_eval_list f p env es = SOME vs ∧ f ≤ f2 ⇒ s0_eval_list f2 p env es = SOME vs)
Proof
  ho_match_mp_tac s0_eval_ind >> rpt strip_tac >>
  gvs[s0_eval_def, AllCaseEqs()] >>
  TRY (Cases_on ‘f2’ >> gvs[] >>
       ‘f − 1 ≤ n’ by decide_tac >>
       ‘f ≤ SUC n’ by decide_tac >>
       res_tac >> gvs[] >> NO_TAC) >>
  res_tac >> gvs[]
QED

Theorem s0_eval_mono:
  ∀f1 f2 p env e v.
    s0_eval f1 p env e = SOME v ∧ f1 ≤ f2 ⇒ s0_eval f2 p env e = SOME v
Proof
  metis_tac[s0_eval_mono_mut]
QED

val _ = export_theory ();
