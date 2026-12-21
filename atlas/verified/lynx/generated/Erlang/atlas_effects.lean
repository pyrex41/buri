module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

set_option maxHeartbeats 4000000

set_option maxRecDepth 5000

namespace Erlang.atlas_effects

section

set_option «match».ignoreUnusedAlts true

def «plan/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let lynxGenerated0 ← Erlang.erlang.«=:=/2» _1 _0
  (match lynxGenerated0 with
    | Lynx.Term.atom "true" => pure (Lynx.Term.atom "unchanged")
    | Lynx.Term.atom "false" => pure (Lynx.Term.atom "persist")
    | lynxUnmatched0 =>
      Except.error
        (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", lynxUnmatched0])))

def «release/2» (_0 : Lynx.Term) (vEffects : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.atom "ok" => pure (Lynx.Term.tuple #[Lynx.Term.atom "ready", vEffects])
  | _4 => pure (Lynx.Term.atom "blocked")

def «frame/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term := do
  let lynxGenerated0 ← Erlang.erlang.«=:=/2» _0 _1
  (match lynxGenerated0 with
    | Lynx.Term.atom "true" => pure (Lynx.Term.tuple #[Lynx.Term.atom "complete", _2])
    | Lynx.Term.atom "false" => pure (Lynx.Term.atom "trailing")
    | lynxUnmatched0 =>
      Except.error
        (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", lynxUnmatched0])))

def «admit/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0 with
      | Lynx.Term.tuple ⟨[Lynx.Term.atom "message_queue_len", vN@(Lynx.Term.integer _)]⟩ =>
        Lynx.Except.guard
          (Lynx.Except.tryWith
            (do
              let _2 ← Erlang.erlang.«>=/2» vN (Lynx.Term.integer 0)
              let _3 ← Erlang.erlang.«</2» vN (Lynx.Term.integer 32)
              let _4 ← Erlang.erlang.«and/2» _2 _3
              Erlang.erlang.«and/2» (Lynx.Term.atom "true") _4)
            (fun vTry => pure vTry)
            (fun lynxException =>
              have vT := Lynx.Exception.classTerm lynxException
              have vR := Lynx.Exception.reason lynxException
              pure (Lynx.Term.atom "false")))
          (fun _ => pure (Lynx.Term.atom "true")) lynxMatchNext
      | _0 => lynxMatchNext ())
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _6 => pure (Lynx.Term.atom "false"))

end

end Erlang.atlas_effects
