module
public import Erlang.atlas_log
public import Lynx
import Lynx.Runner.Elab
@[expose] public section
namespace Erlang
open Lynx
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem tailAux (xs ys : List Term) (v : Term) :
    lists.«nthtail_1/2» (.integer (xs.length + 1)) (.list (v::(xs ++ ys))) =
      .ok (.list ys) := by
  induction xs generalizing v with
  | nil => simp [lists.«nthtail_1/2», Term.list]
  | cons a xs ih =>
    specialize ih a
    rw [lists.«nthtail_1/2».eq_def]
    simp [Term.list]
    split <;> simp_all [Term.list] <;> try omega

theorem tailOK (xs ys : List Term) :
    lists.«nthtail/2» (.integer xs.length) (.list (xs ++ ys)) = .ok (.list ys) := by
  cases xs with
  | nil => cases ys <;> simp [lists.«nthtail/2», Term.list]
  | cons x xs =>
    cases xs with
    | nil => simp [lists.«nthtail/2», Term.list]
    | cons y xs =>
      have aux := tailAux (y::xs) ys x
      have gt : (1:Int) < xs.length + 1 + 1 := by omega
      simp [lists.«nthtail/2»,Term.list,erlang.«and/2»,Lynx.Except.tryWith]
      split <;> simp_all [Term.list,erlang.«and/2», Lynx.Except.tryWith] <;> try omega

theorem patchOK (d p a : List Term) :
    atlas_log.«patch/4» (.integer (d.length + p.length)) (.list (d ++ p))
      (.integer p.length) (.list a) = .ok (.list (a ++ p)) := by
  have h : (p.length:Int) ≤ d.length + p.length := by omega
  simp [h,atlas_log.«patch/4», erlang.«and/2», Lynx.Except.tryWith, tailOK]

theorem splitAux (d p acc : List Term) :
    lists.«split/3» (.integer d.length) (.list (d ++ p)) (.list acc) =
      .ok (.tuple #[.list (acc.reverse ++ d), .list p]) := by
  induction d generalizing acc with
  | nil => simp [lists.«split/3»]
  | cons x xs ih =>
    rw [lists.«split/3».eq_def]
    simp [Term.list]
    have h := ih (x::acc)
    split <;> simp_all [Term.list] <;> try omega

theorem splitOK (d p : List Term) :
    lists.«split/2» (.integer d.length) (.list (d ++ p)) =
      .ok (.tuple #[.list d, .list p]) := by
  have h := splitAux d p []
  simp [lists.«split/2», erlang.«and/2», Lynx.Except.tryWith] at *
  simp [← Term.list_nil, h]

theorem suffixOK (d p : List Term) (t v : Term) :
    atlas_log.«suffix/3» (.integer (d.length + (p.length + 1)))
      (.list (d ++ .cons t v :: p)) (.integer (p.length + 1)) =
      .ok (.tuple #[.list d,t]) := by
  have h : (p.length:Int)+1 ≤ d.length + (p.length+1) := by omega
  have h0 : 0 ≤ (p.length:Int)+1 := by omega
  simp [h0,h,atlas_log.«suffix/3», erlang.«and/2», Lynx.Except.tryWith, splitOK]

theorem preservesOK (a b p : List Term) :
    atlas_log.«preserves/5» (.integer (a.length + p.length)) (.list (a ++ p))
      (.integer (b.length + p.length)) (.list (b ++ p)) (.integer p.length) =
      .ok Term.true := by
  have ha : (p.length:Int) ≤ a.length + p.length := by omega
  have hb : (p.length:Int) ≤ b.length + p.length := by omega
  simp [ha,hb,atlas_log.«preserves/5»,erlang.«and/2»,Lynx.Except.tryWith,tailOK]

theorem nthAux (xs ys : List Term) (v : Term) :
    lists.«nth_1/2» (.integer (xs.length + 1)) (.list (xs ++ v::ys)) =
      .ok v := by
  induction xs with
  | nil => simp [lists.«nth_1/2»,Term.list]
  | cons a xs ih =>
    rw [lists.«nth_1/2».eq_def]
    simp [Term.list]
    split <;> simp_all [Term.list] <;> omega

theorem nthOK (xs ys : List Term) (v : Term) :
    lists.«nth/2» (.integer (xs.length + 1)) (.list (xs ++ v::ys)) =
      .ok v := by
  cases xs with
  | nil => simp [lists.«nth/2», Term.list]
  | cons x xs =>
    have aux := nthAux (x::xs) ys v
    have gt : (1:Int) < xs.length + 1 + 1 := by omega
    simp [lists.«nth/2»,Term.list,erlang.«and/2»,Lynx.Except.tryWith]
    split <;> simp_all [Term.list,erlang.«and/2», Lynx.Except.tryWith] <;> omega

theorem matchesOK (d p : List Term) (t v u : Term) :
    atlas_log.«matches/4» (.integer (d.length + (p.length + 1)))
      (.list (d ++ .cons t v :: p)) (.integer (p.length + 1)) u =
      erlang.«=:=/2» t u := by
  have h : (p.length:Int)+1 ≤ d.length + (p.length+1) := by omega
  have h0 : 0 < (p.length:Int)+1 := by omega
  simp [atlas_log.«matches/4»,h,h0,erlang.«and/2»,Lynx.Except.tryWith, nthOK, erlang.«hd/1»]
  split <;> simp_all [erlang.«and/2»,Lynx.Except.tryWith,nthOK,erlang.«hd/1»] <;> omega

theorem roundTrip (d old p : List Term) (t v : Term) :
    let shared := Term.cons t v :: p
    let k := Term.integer (p.length + 1)
    (do
      let .tuple ⟨[delta,term]⟩ ← atlas_log.«suffix/3»
        (.integer (d.length + (p.length + 1))) (.list (d ++ shared)) k
        | throw (Exception.error (.atom "bad_split"))
      let .atom "true" ← atlas_log.«matches/4»
        (.integer (old.length + (p.length + 1))) (.list (old ++ shared)) k term
        | throw (Exception.error (.atom "mismatch"))
      atlas_log.«patch/4» (.integer (old.length + (p.length + 1)))
        (.list (old ++ shared)) k delta) = .ok (.list (d ++ shared)) := by
  dsimp only
  simp [suffixOK,matchesOK]
  simpa using patchOK old (.cons t v::p) d

theorem suffixEmpty (d : List Term) :
    atlas_log.«suffix/3» (.integer d.length) (.list d) (.integer 0) =
      .ok (.tuple #[.list d,.integer 0]) := by
  have h := splitOK d []
  simp at h
  simp [atlas_log.«suffix/3»,erlang.«and/2»,Lynx.Except.tryWith,h]
end Erlang
