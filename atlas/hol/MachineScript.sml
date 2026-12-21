open HolKernel Parse boolLib bossLib listTheory alistTheory integerTheory SpecializeTheory;
val _ = new_theory "Machine";

Datatype:
  opK = HdK | TlK | PairK | NumK | ConsK | EqK | AddK | SubK | MulK | LtK
      | PerformK | RaiseK | SetK | ValueK
End
Datatype:
  expr = Lit datum | Var num | Local num expr expr | IfK expr expr expr
       | SeqK expr expr | Trap expr expr
       | Lam num (num option) expr | Named num expr | Invoke expr expr
       | Prim opK expr | More expr expr | Enter datum datum
       | Edge num expr | Quoted datum | View expr
End
Type envK = “:(num # datum) list”
Type functions = “:(num # (num list # expr)) list”
Type heapK = “:(num # (num option # expr # envK)) list”
Datatype:
  world = <| supply : num; heap : heapK; globals : envK; events : datum list |>
End
Definition initial_def:
  initial = <| supply := 0; heap := []; globals := []; events := [] |>
End
Definition used_def:
  (used (Lit v) = []) ∧ (used (Var x) = [x]) ∧
  (used (Local x a b) = used a ++ FILTER (λy. y ≠ x) (used b)) ∧
  (used (Lam site arg b) = FILTER (λy. SOME y ≠ arg) (used b)) ∧
  (used (IfK g a b) = used g ++ used a ++ used b) ∧
  (used (SeqK a b) = used a ++ used b) ∧
  (used (Trap a b) = used a ++ used b) ∧
  (used (Named f a) = used a) ∧
  (used (Invoke a b) = used a ++ used b) ∧
  (used (More a b) = used a ++ used b) ∧
  (used (Prim p a) = used a) ∧ (used (Enter f x) = []) ∧ (used (Edge k a) = used a) ∧
  (used (Quoted x) = []) ∧ (used (View a) = used a)
End
Definition closeK_def:
  closeK site arg body (env:envK) w =
    let cap = FILTER (λp. MEM (FST p) (used (Lam site arg body))) env;
        idx = if cap = [] then 2 * site else 2 * w.supply + 1
    in (OK (Proc idx),w with
       <| supply := if cap = [] then w.supply else SUC w.supply;
          heap := (idx,(arg,body,cap))::w.heap |>)
End
Theorem fresh_closure:
  ∀site arg body env w.
    FILTER (λp. MEM (FST p) (used (Lam site arg body))) env ≠ [] ⇒
    FST (closeK site arg body env w) ≠
    FST (closeK site arg body env (SND (closeK site arg body env w)))
Proof
  rpt gen_tac >> strip_tac >> simp [closeK_def] >> decide_tac
QED
Theorem shared_closed:
  FST (closeK site arg body [] w) = OK (Proc (2 * site))
Proof simp [closeK_def]
QED

Definition argsK_def:
  (argsK (Cell a b) = a::argsK b) ∧ (argsK x = [])
End
Definition bad_def:
  bad w = (Fault Nil,w:world)
End
Definition liftK_def:
  liftK (a:answer) (w:world) = (SND a, w with events := w.events ++ FST a)
End
Definition stepK_def:
  (stepK HdK [a] w = liftK (headD a) w) ∧
  (stepK TlK [a] w = liftK (tailD a) w) ∧
  (stepK PairK [a] w = liftK (pairD a) w) ∧
  (stepK NumK [a] w = liftK (numberD a) w) ∧
  (stepK ConsK [a;b] w = (OK (Cell a b),w)) ∧
  (stepK EqK [a;b] w = liftK (equalD a b) w) ∧
  (stepK AddK [a;b] w = liftK (addD a b) w) ∧
  (stepK SubK [a;b] w = liftK (subD a b) w) ∧
  (stepK MulK [a;b] w = liftK (mulD a b) w) ∧
  (stepK LtK [a;b] w = liftK (lessD a b) w) ∧
  (stepK PerformK [a] w = liftK (effect a) w) ∧
  (stepK RaiseK [a] w = (Fault a,w)) ∧
  (stepK SetK [Sym k;v] w = (OK v,w with globals := (k,v)::w.globals)) ∧
  (stepK ValueK [Sym k] w =
    case ALOOKUP w.globals k of SOME v => (OK v,w) | NONE => bad w) ∧
  (stepK p args w = bad w)
End
Definition nextK_def:
  nextK (s,w:world) (k:datum -> world -> status # world) =
    case s of OK v => k v w | _ => (s,w)
End
Definition evalK_def:
  (evalK (prog:functions) 0 (env:envK) e (w:world) = (Timeout,w)) ∧
  (evalK prog (SUC n) env e w =
   let go = evalK prog n env in
   case e of
     Lit v => (OK v,w)
   | Var x => (case ALOOKUP env x of SOME v => (OK v,w) | NONE => (OK (Sym x),w))
   | Local x a b => nextK (go a w) (λv. evalK prog n ((x,v)::env) b)
   | SeqK a b => nextK (go a w) (λv. go b)
   | IfK g a b => nextK (go g w) (λv h.
       if v = Sym 1 then go a h else if v = Sym 0 then go b h else bad h)
   | Trap a handler =>
       (case go a w of
         (Fault err,h) => nextK (go handler h) (λf. go (Enter f (Cell err Nil)))
       | r => r)
   | Lam site arg body => closeK site arg body env w
   | More a rest => nextK (go a w) (λx h. nextK (go rest h) (λxs t. (OK (Cell x xs),t)))
   | Prim p a => nextK (go a w) (λxs. stepK p (argsK xs))
   | Named f a => nextK (go a w) (λxs h.
       case ALOOKUP prog f of
         NONE => bad h
       | SOME (params,body) =>
         if LENGTH params = LENGTH (argsK xs)
         then evalK prog n (ZIP (params,argsK xs)) body h else bad h)
   | Invoke oper args => nextK (go oper w) (λf h. nextK (go args h) (λxs. go (Enter f xs)))
   | Edge f a => go (Named f a) w
   | View a => go a w
   | Quoted v => (OK v,w)
   | Enter f xs =>
       case f of
         Proc id =>
           (case ALOOKUP w.heap id of
              NONE => bad w
            | SOME (arg,b,cap) =>
               (case (arg,xs) of
                  (NONE,Nil) => evalK prog n cap b w
                | (SOME v,Cell x rest) =>
                    (let r = evalK prog n ((v,x)::cap) b w
                     in if rest = Nil then r else nextK r (λg. go (Enter g rest)))
                | _ => bad w))
       | _ => bad w)
End
Definition observeK_def:
  observeK (r,w:world) = (w.events,r)
End
Theorem lookup_capture:
  evalK prog (SUC n) ((v,x)::env) (Var v) w = (OK x,w)
Proof simp [evalK_def]
QED
Theorem timeout_uncatchable:
  evalK prog n env a w = (Timeout,h) ⇒
  evalK prog (SUC n) env (Trap a b) w = (Timeout,h)
Proof simp [Once evalK_def]
QED
(* The linker resolves names to natural numbers. Lower the residual annotations
   and reconstruct executable constant lists, with no optimization rules. *)
Definition literalK_def:
  (literalK (Cell x y) = Prim ConsK (More (literalK x) (More (literalK y) (Lit Nil)))) ∧
  (literalK v = Lit v)
End
Definition emitK_def:
  (emitK (Quoted v) = literalK v) ∧
  (emitK (View e) = emitK e) ∧
  (emitK (Edge k xs) = Named k (emitK xs)) ∧
  (emitK (Lam s a b) = Lam s a (emitK b)) ∧
  (emitK (IfK g a b) = IfK (emitK g) (emitK a) (emitK b)) ∧
  (emitK (Prim p a) = Prim p (emitK a)) ∧
  (emitK (SeqK a b) = SeqK (emitK a) (emitK b)) ∧
  (emitK (Invoke a b) = Invoke (emitK a) (emitK b)) ∧
  (emitK (More a b) = More (emitK a) (emitK b)) ∧
  (emitK (Named k a) = Named k (emitK a)) ∧
  (emitK (Local x a b) = Local x (emitK a) (emitK b)) ∧
  (emitK (Trap a b) = Trap (emitK a) (emitK b)) ∧
  (emitK x = x)
End
Definition decodeK_def:
  decodeK (ds:functions) =
    MAP (λ(name,params,b). (name,params,emitK b)) ds
End
Theorem decoded_execution:
  decodeK ds = code ⇒ ∀n env e w. evalK (decodeK ds) n env e w = evalK code n env e w
Proof simp []
QED
Theorem apply_capture:
  ALOOKUP w.heap id = SOME (SOME v,b,cap) ⇒
  evalK prog (SUC n) env (Enter (Proc id) (Cell x Nil)) w =
  evalK prog n ((v,x)::cap) b w
Proof simp [Once evalK_def]
QED
Theorem force_capture:
  ALOOKUP w.heap id = SOME (NONE,b,cap) ⇒
  evalK prog (SUC n) env (Enter (Proc id) Nil) w = evalK prog n cap b w
Proof simp [Once evalK_def]
QED
val _ = export_theory();
