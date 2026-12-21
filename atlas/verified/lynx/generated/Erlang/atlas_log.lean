module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang
public import Erlang.lists

@[expose] public section

set_option maxHeartbeats 4000000

set_option maxRecDepth 5000

namespace Erlang.atlas_log

section

set_option «match».ignoreUnusedAlts true

def «patch/4» (_0 : Lynx.Term) (vOld : Lynx.Term) (_2 : Lynx.Term) (vAdded : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match (generalizing := false) _0, _2 with
      | vOldSize, vKeep =>
        Lynx.Except.guard
          (do
            let _4 ← Erlang.erlang.«>=/2» vKeep (Lynx.Term.integer 0)
            let _5 ← Erlang.erlang.«=</2» vKeep vOldSize
            Erlang.erlang.«and/2» _4 _5)
          (fun _ => do
            let _6 ← Erlang.erlang.«-/2» vOldSize vKeep
            let _7 ← Erlang.lists.«nthtail/2» _6 vOld
            Erlang.erlang.«++/2» vAdded _7)
          lynxMatchNext)
    (fun (_ : Unit) =>
      match (generalizing := false) _0, _2 with
      | _11, _9 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause")))

def «suffix/3» (_0 : Lynx.Term) (vLog : Lynx.Term) (_2 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match (generalizing := false) _0, _2 with
      | vSize, vKeep =>
        Lynx.Except.guard
          (do
            let _3 ← Erlang.erlang.«>=/2» vKeep (Lynx.Term.integer 0)
            let _4 ← Erlang.erlang.«=</2» vKeep vSize
            Erlang.erlang.«and/2» _3 _4)
          (fun _ => do
            let _5 ← Erlang.erlang.«-/2» vSize vKeep
            let lynxGenerated0 ← Erlang.lists.«split/2» _5 vLog
            (match lynxGenerated0 with
              | Lynx.Term.tuple ⟨[vDelta, vPrefix]⟩ =>
                match vPrefix with
                | Lynx.Term.nil => pure (Lynx.Term.tuple #[vDelta, Lynx.Term.integer 0])
                | Lynx.Term.cons (Lynx.Term.cons vTerm _11) _12 =>
                  pure (Lynx.Term.tuple #[vDelta, vTerm])
                | _7 =>
                  Except.error
                    (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", _7]))
              | _6 =>
                Except.error
                  (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "badmatch", _6]))))
          lynxMatchNext)
    (fun (_ : Unit) =>
      match (generalizing := false) _0, _2 with
      | _10, _8 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause")))

def «matches/4» (_0 : Lynx.Term) (vLog : Lynx.Term) (_2 : Lynx.Term) (vTerm : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  match _0, _2 with
  | _14, Lynx.Term.integer 0 => Erlang.erlang.«=:=/2» vTerm (Lynx.Term.integer 0)
  | _0, _2 =>
    (fun {lynxValue : Type}
          (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
          (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
        lynxBody lynxNext)
      (fun lynxMatchNext =>
        match (generalizing := false) _0, _2 with
        | vSize, vKeep =>
          Lynx.Except.guard
            (do
              let _4 ← Erlang.erlang.«>/2» vKeep (Lynx.Term.integer 0)
              let _5 ← Erlang.erlang.«=</2» vKeep vSize
              Erlang.erlang.«and/2» _4 _5)
            (fun _ => do
              let _6 ← Erlang.erlang.«-/2» vSize vKeep
              let _7 ← Erlang.erlang.«+/2» _6 (Lynx.Term.integer 1)
              let _8 ← Erlang.lists.«nth/2» _7 vLog
              let _9 ← Erlang.erlang.«hd/1» _8
              Erlang.erlang.«=:=/2» _9 vTerm)
            lynxMatchNext)
      (fun (_ : Unit) =>
        match (generalizing := false) _0, _2 with
        | _16, _18 => pure (Lynx.Term.atom "false"))

def «preserves/5» (_0 : Lynx.Term) (vOld : Lynx.Term) (_2 : Lynx.Term) (vNew : Lynx.Term)
    (_4 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match (generalizing := false) _0, _2, _4 with
      | vOldSize, vSize, vCommitted =>
        Lynx.Except.guard
          (Lynx.Except.tryWith
            (do
              let _5 ← Erlang.erlang.«>=/2» vCommitted (Lynx.Term.integer 0)
              let _6 ← Erlang.erlang.«=</2» vCommitted vOldSize
              let _7 ← Erlang.erlang.«=</2» vCommitted vSize
              let _8 ← Erlang.erlang.«and/2» _6 _7
              Erlang.erlang.«and/2» _5 _8)
            (fun vTry => pure vTry)
            (fun lynxException =>
              have vT := Lynx.Exception.classTerm lynxException
              have vR := Lynx.Exception.reason lynxException
              pure (Lynx.Term.atom "false")))
          (fun _ => do
            let _11 ← Erlang.erlang.«-/2» vSize vCommitted
            let _12 ← Erlang.lists.«nthtail/2» _11 vNew
            let _9 ← Erlang.erlang.«-/2» vOldSize vCommitted
            let _10 ← Erlang.lists.«nthtail/2» _9 vOld
            Erlang.erlang.«=:=/2» _12 _10)
          lynxMatchNext)
    (fun (_ : Unit) =>
      match (generalizing := false) _0, _2, _4 with
      | _18, _20, _22 => pure (Lynx.Term.atom "false"))

end

end Erlang.atlas_log
