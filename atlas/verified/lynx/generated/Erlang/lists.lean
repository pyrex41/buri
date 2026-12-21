module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.lists

@[expose] public section

set_option maxHeartbeats 4000000

set_option maxRecDepth 5000

namespace Erlang.lists

section

set_option «match».ignoreUnusedAlts true

def «nth_1/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _1 with
  | Lynx.Term.integer 1, Lynx.Term.cons vH _5 => pure vH
  | vN, Lynx.Term.cons _6 vT => do
    let _2 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
    «nth_1/2» _2 vT
  | _4, _3 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

def «nthtail_1/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _1 with
  | Lynx.Term.integer 1, Lynx.Term.cons _5 vT => pure vT
  | vN, Lynx.Term.cons _6 vT => do
    let _2 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
    «nthtail_1/2» _2 vT
  | _4, _3 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

def «split/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (vR : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  match _0, _1 with
  | Lynx.Term.integer 0, vL => do
    let _3 ← Erlang.lists.«reverse/2» vR Lynx.Term.nil
    pure (Lynx.Term.tuple #[_3, vL])
  | vN, Lynx.Term.cons vH vT => do
    let _4 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
    «split/3» _4 vT (Lynx.Term.cons vH vR)
  | _8, Lynx.Term.nil => pure (Lynx.Term.atom "badarg")
  | _7, _6 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

def «nth/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _1 with
  | Lynx.Term.integer 1, Lynx.Term.cons vH _6 => pure vH
  | _0, _1 =>
    (fun {lynxValue : Type}
          (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
          (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
        lynxBody lynxNext)
      (fun lynxMatchNext =>
        match _0, _1 with
        | vN@(Lynx.Term.integer _), vL@(Lynx.Term.cons _7 _8) =>
          Lynx.Except.guard
            (do
              let _3 ← Erlang.erlang.«>/2» vN (Lynx.Term.integer 1)
              Erlang.erlang.«and/2» (Lynx.Term.atom "true") _3)
            (fun _ => «nth_1/2» vN vL) lynxMatchNext
        | _0, _1 => lynxMatchNext ())
      (fun (_ : Unit) =>
        match (generalizing := false) _0, _1 with
        | _5, _4 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause")))

def «nthtail/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _1 with
  | Lynx.Term.integer 0, Lynx.Term.nil => pure Lynx.Term.nil
  | Lynx.Term.integer 0, vL@(Lynx.Term.cons _6 _7) => pure vL
  | Lynx.Term.integer 1, Lynx.Term.cons _8 vT => pure vT
  | _0, _1 =>
    (fun {lynxValue : Type}
          (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
          (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
        lynxBody lynxNext)
      (fun lynxMatchNext =>
        match _0, _1 with
        | vN@(Lynx.Term.integer _), vL@(Lynx.Term.cons _9 _10) =>
          Lynx.Except.guard
            (do
              let _3 ← Erlang.erlang.«>/2» vN (Lynx.Term.integer 1)
              Erlang.erlang.«and/2» (Lynx.Term.atom "true") _3)
            (fun _ => «nthtail_1/2» vN vL) lynxMatchNext
        | _0, _1 => lynxMatchNext ())
      (fun (_ : Unit) =>
        match (generalizing := false) _0, _1 with
        | _5, _4 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause")))

def «split/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0, _1 with
      | vN@(Lynx.Term.integer _), vList =>
        Lynx.Except.guard
          (Lynx.Except.tryWith
            (do
              let _3 ← Erlang.erlang.«>=/2» vN (Lynx.Term.integer 0)
              let _4 ← Erlang.erlang.«is_list/1» vList
              let _5 ← Erlang.erlang.«and/2» _3 _4
              Erlang.erlang.«and/2» (Lynx.Term.atom "true") _5)
            (fun vTry => pure vTry)
            (fun lynxException =>
              have vT := Lynx.Exception.classTerm lynxException
              have vR := Lynx.Exception.reason lynxException
              pure (Lynx.Term.atom "false")))
          (fun _ => do
            let lynxGenerated0 ← «split/3» vN vList Lynx.Term.nil
            (match lynxGenerated0 with
              | vResult@(Lynx.Term.tuple ⟨[_9, _10]⟩) => pure vResult
              | vFault@(Lynx.Term.atom _) =>
                Erlang.erlang.«error/2» vFault (Lynx.Term.list [vN, vList])
              | _6 =>
                Except.error
                  (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", _6]))))
          lynxMatchNext
      | _0, _1 => lynxMatchNext ())
    (fun (_ : Unit) =>
      match (generalizing := false) _0, _1 with
      | vN, vList => Erlang.erlang.«error/2» (Lynx.Term.atom "badarg") (Lynx.Term.list [vN, vList]))

end

end Erlang.lists
