module

public import Lynx
import Lynx.Runner.Elab
public import Erlang.atlas_effects
public import Erlang.atlas_log
public import Lynx.Modules.Erlang.erlang

@[expose] public section

set_option maxHeartbeats 4000000

set_option maxRecDepth 5000

namespace Erlang.atlas_laws

section

set_option «match».ignoreUnusedAlts true

def «replace_ok/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term := do
  let _3 ←
    Erlang.atlas_log.«patch/4» (Lynx.Term.integer 2) (Lynx.Term.list [_0, _1]) (Lynx.Term.integer 1)
        (Lynx.Term.list [_2])
  Erlang.erlang.«=:=/2» _3 (Lynx.Term.list [_2, _1])

def «suffix_ok/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _2 ←
    Erlang.atlas_log.«suffix/3» (Lynx.Term.integer 2) (Lynx.Term.list [_0, Lynx.Term.list [_1]])
        (Lynx.Term.integer 1)
  Erlang.erlang.«=:=/2» _2 (Lynx.Term.tuple #[Lynx.Term.list [_0], _1])

def «matches_ok/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Erlang.atlas_log.«matches/4» (Lynx.Term.integer 2) (Lynx.Term.list [_0, Lynx.Term.list [_1]])
    (Lynx.Term.integer 1) _1

def «preserves_ok/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  Erlang.atlas_log.«preserves/5» (Lynx.Term.integer 2) (Lynx.Term.list [_0, _1])
    (Lynx.Term.integer 2) (Lynx.Term.list [_2, _1]) (Lynx.Term.integer 1)

def «zero_ok/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Erlang.atlas_log.«matches/4» _0 _1 (Lynx.Term.integer 0) (Lynx.Term.integer 0)

def «plan_ok/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let lynxGenerated0 ← Erlang.erlang.«=:=/2» _0 _1
  (match lynxGenerated0 with
    | Lynx.Term.atom "true" => do
      let _2 ← Erlang.atlas_effects.«plan/2» _0 _1
      Erlang.erlang.«=:=/2» _2 (Lynx.Term.atom "unchanged")
    | Lynx.Term.atom "false" => do
      let _3 ← Erlang.atlas_effects.«plan/2» _0 _1
      Erlang.erlang.«=:=/2» _3 (Lynx.Term.atom "persist")
    | lynxUnmatched0 =>
      Except.error
        (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", lynxUnmatched0])))

def «release_ok/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _1 ← Erlang.atlas_effects.«release/2» (Lynx.Term.atom "ok") _0
  Erlang.erlang.«=:=/2» _1 (Lynx.Term.tuple #[Lynx.Term.atom "ready", _0])

def «fail_ok/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _2 ← Erlang.atlas_effects.«release/2» (Lynx.Term.tuple #[Lynx.Term.atom "error", _0]) _1
  Erlang.erlang.«=:=/2» _2 (Lynx.Term.atom "blocked")

def «frame_ok/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term := do
  let lynxGenerated0 ← Erlang.erlang.«=:=/2» _0 _1
  (match lynxGenerated0 with
    | Lynx.Term.atom "true" => do
      let _3 ← Erlang.atlas_effects.«frame/3» _0 _1 _2
      Erlang.erlang.«=:=/2» _3 (Lynx.Term.tuple #[Lynx.Term.atom "complete", _2])
    | Lynx.Term.atom "false" => do
      let _4 ← Erlang.atlas_effects.«frame/3» _0 _1 _2
      Erlang.erlang.«=:=/2» _4 (Lynx.Term.atom "trailing")
    | lynxUnmatched0 =>
      Except.error
        (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", lynxUnmatched0])))

def «queue_requires/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Erlang.erlang.«is_integer/1» _0

def «queue_ok/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _4 ←
    Erlang.atlas_effects.«admit/1» (Lynx.Term.tuple #[Lynx.Term.atom "message_queue_len", _0])
  let _2 ← Erlang.erlang.«>=/2» _0 (Lynx.Term.integer 0)
  let _1 ← Erlang.erlang.«=</2» _0 (Lynx.Term.integer 31)
  let _3 ← Erlang.erlang.«and/2» _2 _1
  Erlang.erlang.«=:=/2» _4 _3

end

end Erlang.atlas_laws
