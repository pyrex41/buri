import Refinement
import Lean.Data.Json
open Lean Atlas
deriving instance FromJson for Node
deriving instance FromJson for Msg
structure Check where
  id : Nat
  k : Nat
  state : Node
  event : Msg
  expected : Node × List Wire
  deriving FromJson

def code (c : List Nat) := c.foldl (fun a v => a * 1000000000 + v) 0

def logStr (l : Log) := l.foldr (fun (t,c) rest =>
  s!"e({t},{code c},{rest})") "nil"

def nodeStr (a : Node) :=
  let m := a.marks.foldr (fun (j,v) acc => s!"m({j},{v},{acc})") "empty"
  s!"s({a.t},{a.v},{a.r},{a.leader},{logStr a.log},{a.c},{m})"

def msgStr : Msg → String
 | .timeout => "timeout"
 | .beat => "beat"
 | .crash => "crash"
 | .client v => s!"client({code v})"
 | .vote t j n u => s!"vote({t},{j},{n},{u})"
 | .grant t j => s!"grant({t},{j})"
 | .append t j l c => s!"app({t},{j},{logStr l},{c})"
 | .ack t j x => s!"ack({t},{j},{x})"
 | .notice t j => s!"notice({t},{j})"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let raw ← input.getLine
    if raw.isEmpty then break
    let check : Check ← IO.ofExcept (Json.parse raw >>= fromJson?)
    let ⟨i,k,s,m,a⟩ := check
    let r := Shen.step i k s m
    if r != some a then throw (IO.userError s!"disagreement {raw} {repr r}")
    let target := Maude.step i k (flip s) (mirror m)
    if target != project r then throw (IO.userError "simulation error")
    let some (n,sends) := target | throw (IO.userError "conflict")
    let sent ← match sends with
      | [] => pure "quiet"
      | [(j,e)] => pure s!"send({j},{msgStr e})"
      | _ => throw (IO.userError "unexpected sends")
    IO.println s!"red step({i},{k},{nodeStr (flip s)},{msgStr (mirror m)}) == ok({nodeStr n},{sent}) ."
