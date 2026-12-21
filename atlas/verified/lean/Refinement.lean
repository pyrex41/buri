import Std
set_option autoImplicit false
namespace Atlas

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x < y then y::ins x ys else x::y::ys

def descending : List Nat → List Nat
  | [] => []
  | x::xs => ins x (descending xs)

theorem ins_perm (x : Nat) (l : List Nat) : (ins x l).Perm (x::l) := by
  induction l with
  | nil => simp [ins]
  | cons y l ih =>
    simp only [ins]
    split
    · exact (ih.cons y).trans (.swap x y l)
    · exact .refl _

theorem sorted (l : List Nat) :
    (descending l).Pairwise (· ≥ ·) ∧ (descending l).Perm l := by
  have insertSorted (x : Nat) (m : List Nat) (p : m.Pairwise (· ≥ ·)) :
      (ins x m).Pairwise (· ≥ ·) := by
    induction m with
    | nil => simp [ins]
    | cons y ys ih =>
      obtain ⟨hy,ht⟩ := List.pairwise_cons.mp p
      simp only [ins]
      split
      · refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
        intro z hz
        rcases List.mem_cons.mp ((ins_perm x ys).mem_iff.mp hz) with rfl | h
        · omega
        · exact hy z h
      · refine List.pairwise_cons.mpr ⟨?_,p⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · omega
        · have := hy z h
          omega
  induction l with
  | nil => simp [descending]
  | cons x xs ih => exact ⟨insertSorted x _ ih.1,(ins_perm x _).trans (ih.2.cons x)⟩

def votes (xs : List Nat) (t : Nat) := (xs.filter (fun n => decide (t ≤ n))).length
def rank (xs : List Nat) (k : Nat) := ((descending xs)[k]?).getD 0

theorem rank_iff (xs : List Nat) (k t : Nat) (pos : 0 < t) :
    t ≤ rank xs k ↔ k < votes xs t := by
  obtain ⟨hs,hp⟩ := sorted xs
  unfold rank votes
  rw [← (hp.filter (fun n => decide (t ≤ n))).length_eq]
  generalize descending xs = l at hs ⊢
  induction l generalizing k with
  | nil => simp [Nat.not_le_of_gt pos]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
    by_cases h : t ≤ x
    · cases k with
      | zero => simp [h]
      | succ k => simpa [List.filter_cons,h] using ih k hxs
    · have emp : (xs.filter (fun n => decide (t ≤ n))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro n hn
        have := hx n hn
        simp; omega
      cases k with
      | zero => simp [h,emp]
      | succ k => simpa [List.filter_cons,h,emp] using ih k hxs

-- Abstract quorum uses only counts, with index k denoting k+1 other voters.
def supported (xs : List Nat) (k q : Nat) :=
  ∀ t : Nat, 0 < t → (t ≤ q ↔ k < votes xs t)
theorem unique_rank {xs : List Nat} {k a b : Nat}
    (ha : supported xs k a) (hb : supported xs k b) : a = b := by
  by_cases h : a < b
  · have := (ha b (by omega)).mpr ((hb b (by omega)).mp (by omega))
    omega
  by_cases g : b < a
  · have := (hb a (by omega)).mpr ((ha a (by omega)).mp (by omega))
    omega
  omega

def fastRank (xs : List Nat) (k : Nat) :=
  match k,xs with
  | 0,[a,b] => if a < b then b else a
  | _,_ => rank xs k

theorem fast_correct (xs : List Nat) (k : Nat) : supported xs k (fastRank xs k) := by
  have eq : fastRank xs k = rank xs k := by
    unfold fastRank
    split
    · simp only [rank,descending,ins]; split <;> rfl
    · rfl
  rw [eq]
  exact fun t p => rank_iff xs k t p

-- The abstract quorum is obtained by counting, starting at the largest mark.
def scan (l : List Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if k < votes l (n+1) then n+1 else scan l k n

theorem scan_rank (l : List Nat) (k n : Nat) :
    scan l k n = min n (fastRank l k) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan, ← fast_correct l k (n+1) (by omega), ih]
    split <;> omega

def counted (l : List Nat) (k : Nat) := scan l k (l.foldr max 0)

theorem quorum (l : List Nat) (k : Nat) : fastRank l k = counted l k := by
  unfold counted
  rw [scan_rank]
  have ub (n : Nat) (h : n ∈ l) : n ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
      simp only [List.foldr_cons]
      cases List.mem_cons.mp h with
      | inl he => omega
      | inr ht => have := ih ht; omega
  apply Eq.symm
  apply Nat.min_eq_right
  by_cases bad : fastRank l k ≤ l.foldr max 0
  · exact bad
  have pos := (fast_correct l k _ (by omega : 0 < fastRank l k)).mp (Nat.le_refl _)
  have emp : (l.filter (fun n => decide (fastRank l k ≤ n))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro n hn
    have := ub n hn
    simp; omega
  simp [votes,emp] at pos

abbrev Entry := Nat × List Nat
abbrev Log := List Entry
abbrev Marks := List (Nat × Nat)
structure Node where
  t : Nat
  v : Nat
  r : Nat
  leader : Nat
  log : Log
  c : Nat
  marks : Marks
  deriving DecidableEq, Repr

inductive Msg where
  | timeout | beat | crash
  | client (cmd : List Nat)
  | vote (t src n last : Nat)
  | grant (t src : Nat)
  | append (t src : Nat) (log : Log) (c : Nat)
  | ack (t src index : Nat)
  | notice (t src : Nat)
  deriving DecidableEq, Repr

abbrev Wire := Nat × Msg
abbrev Result := Option (Node × List Wire)

def flip (s : Node) : Node := {s with log := s.log.reverse}
def mirror : Msg → Msg
  | .append t j xs c => .append t j xs.reverse c
  | e => e
def out (w : Wire) : Wire := (w.1,mirror w.2)
def project (r : Result) : Result := r.map fun (s,p) => (flip s,p.map out)
def emit (s : Node) (p : List Wire := []) : Result := some (s,p)
def clear (m : Marks) : Marks := m.map fun (i,_) => (i,0)
def bump (m : Marks) (j x : Nat) : Marks := m.map fun (i,v) =>
  (i, if i = j ∧ v < x then x else v)
def record (m : Marks) (j x : Nat) : Marks := m.map fun (i,v) =>
  (i, if i = j then max v x else v)
theorem bump_eq (m : Marks) (j x : Nat) : bump m j x = record m j x := by
  apply List.map_congr_left
  rintro ⟨i,v⟩ _
  simp only [Prod.mk.injEq]
  by_cases h : i = j <;> simp [h] <;> split <;> omega

def reset (s : Node) : Node :=
  {s with r := 0, leader := 0, marks := clear s.marks}
def higher (s : Node) (t : Nat) : Node :=
  if s.t < t then {reset s with t := t, v := 0} else s

def stamp (o : Option Entry) : Nat := (o.map Prod.fst).getD 0
def broadcast (id : Nat) (s : Node) : Result :=
  emit s [(0,.append s.t id s.log s.c)]
def follow (s : Node) (j : Nat) (xs : Log) (c : Nat) : Node :=
  {reset s with leader := j, log := xs, c := max s.c c}

namespace Shen
def add (id : Nat) (s : Node) (cmd : List Nat) : Result :=
  broadcast id {s with r := 2, leader := id, log := (s.t,cmd)::s.log}
def election (id : Nat) (s : Node) : Result :=
  emit {reset s with t := s.t+1, v := id, r := 1}
    [(0,.vote (s.t+1) id s.log.length (stamp s.log.head?))]
def request (id : Nat) (s : Node) (j n u : Nat) : Result :=
  let last := stamp s.log.head?
  if (s.v = 0 ∨ s.v = j) ∧ (last < u ∨ (last = u ∧ s.log.length < n+1)) then
    emit {reset s with v := j} [(j,.grant s.t id)]
  else emit s
def merge (id : Nat) (s : Node) (j : Nat) (xs : Log) (c : Nat) : Result :=
  let reply := [(j,Msg.ack s.t id xs.length)]
  if xs.length < s.log.length ∧ xs = s.log.drop (s.log.length-xs.length) then
    emit (follow s j s.log c) reply
  else if s.c < xs.length+1 ∧ xs.drop (xs.length-s.c) = s.log.drop (s.log.length-s.c) then
    emit (follow s j xs c) reply
  else none
def advance (s : Node) (q : Nat) : Result :=
  if s.c < q ∧ q < s.log.length+1 ∧ s.t = stamp (s.log.drop (s.log.length-q)).head?
    then emit {s with c := q} else emit s
def grant (id k : Nat) (s : Node) (j : Nat) : Result :=
  let m := bump s.marks j 1
  if fastRank (m.map Prod.snd) k = 0 then emit {s with marks := m}
  else add id {s with marks := clear m} [0,0,0]
def ack (k : Nat) (s : Node) (j x : Nat) : Result :=
  let m := bump s.marks j x
  advance {s with marks := m} (fastRank (m.map Prod.snd) k)
end Shen

namespace Maude
def add (id : Nat) (s : Node) (cmd : List Nat) : Result :=
  broadcast id {s with r := 2, leader := id, log := s.log ++ [(s.t,cmd)]}
def election (id : Nat) (s : Node) : Result :=
  emit {reset s with t := s.t+1, v := id, r := 1}
    [(0,.vote (s.t+1) id s.log.length (stamp s.log.getLast?))]
def request (id : Nat) (s : Node) (j n u : Nat) : Result :=
  let last := stamp s.log.getLast?
  if (s.v = 0 ∨ s.v = j) ∧ (last < u ∨ (last = u ∧ s.log.length ≤ n)) then
    emit {reset s with v := j} [(j,.grant s.t id)]
  else emit s
def merge (id : Nat) (s : Node) (j : Nat) (xs : Log) (c : Nat) : Result :=
  let reply := [(j,Msg.ack s.t id xs.length)]
  if xs.length < s.log.length ∧ xs = s.log.take xs.length then
    emit (follow s j s.log c) reply
  else if s.c ≤ xs.length ∧ xs.take s.c = s.log.take s.c then
    emit (follow s j xs c) reply
  else none
def advance (s : Node) (q : Nat) : Result :=
  if s.c < q ∧ q ≤ s.log.length ∧ s.t = stamp (s.log.take q).getLast?
    then emit {s with c := q} else emit s
def grant (id k : Nat) (s : Node) (j : Nat) : Result :=
  let m := record s.marks j 1
  if votes (m.map Prod.snd) 1 ≤ k then emit {s with marks := m}
  else add id {s with marks := clear m} [0,0,0]
def ack (k : Nat) (s : Node) (j x : Nat) : Result :=
  let m := record s.marks j x
  advance {s with marks := m} (counted (m.map Prod.snd) k)
end Maude

theorem add_ok (i : Nat) (s : Node) (v : List Nat) :
    project (Shen.add i s v) = Maude.add i (flip s) v := by
  simp [Shen.add,Maude.add,broadcast,emit,project,out,mirror,flip]
theorem elect_ok (i : Nat) (s : Node) :
    project (Shen.election i s) = Maude.election i (flip s) := by
  simp [Shen.election,Maude.election,emit,project,out,mirror,flip,reset]
theorem request_ok (i : Nat) (s : Node) (j n u : Nat) :
    project (Shen.request i s j n u) = Maude.request i (flip s) j n u := by
  simp [Shen.request,Maude.request,emit,project,flip,reset,Nat.lt_succ_iff]
  split <;> rfl
theorem merge_ok (i : Nat) (s : Node) (j : Nat) (xs : Log) (c : Nat) :
    project (Shen.merge i s j xs c) = Maude.merge i (flip s) j xs.reverse c := by
  simp [Shen.merge,Maude.merge,emit,project,flip,follow,reset,Nat.lt_succ_iff,List.take_reverse]
  split
  · rfl
  · split <;> rfl
theorem advance_ok (s : Node) (q : Nat) :
    project (Shen.advance s q) = Maude.advance (flip s) q := by
  simp [Shen.advance,Maude.advance,emit,project,flip,List.take_reverse,Nat.lt_succ_iff]
  split <;> rfl
theorem ack_ok (k : Nat) (s : Node) (j x : Nat) :
    project (Shen.ack k s j x) = Maude.ack k (flip s) j x := by
  simp only [Shen.ack,Maude.ack,bump_eq,quorum,advance_ok]
  rfl
theorem grant_ok (i k : Nat) (s : Node) (j : Nat) :
    project (Shen.grant i k s j) = Maude.grant i k (flip s) j := by
  have zero (l : List Nat) : fastRank l k = 0 ↔ votes l 1 ≤ k := by
    have := fast_correct l k 1 (by decide)
    omega
  simp only [Shen.grant,Maude.grant,bump_eq,zero]
  unfold flip
  simp only
  split
  · rfl
  · rw [add_ok]; rfl

-- Term processing is common to the packet classes. Rejection is observable.
def recv (i : Nat) (s : Node) (t j : Nat) (handle : Node → Result) : Result :=
  if t < s.t then emit s [(j,.notice s.t i)] else handle (higher s t)

def Shen.step (i k : Nat) (s : Node) : Msg → Result
  | .timeout => Shen.election i s
  | .beat => if s.r = 2 then broadcast i s else emit s
  | .client v => if s.r = 2 then Shen.add i s v else emit s
  | .crash => emit (reset s)
  | .vote t j n u => recv i s t j fun a => Shen.request i a j n u
  | .append t j l c => recv i s t j fun a => Shen.merge i a j l c
  | .notice t j => recv i s t j fun a => emit a
  | .grant t j => recv i s t j fun a => if a.r = 1 then Shen.grant i k a j else emit a
  | .ack t j x => recv i s t j fun a => if a.r = 2 then Shen.ack k a j x else emit a

def Maude.step (i k : Nat) (s : Node) : Msg → Result
  | .timeout => Maude.election i s
  | .beat => if s.r = 2 then broadcast i s else emit s
  | .client v => if s.r = 2 then Maude.add i s v else emit s
  | .crash => emit (reset s)
  | .vote t j n u => recv i s t j fun a => Maude.request i a j n u
  | .append t j l c => recv i s t j fun a => Maude.merge i a j l c
  | .notice t j => recv i s t j fun a => emit a
  | .grant t j => recv i s t j fun a => if a.r = 1 then Maude.grant i k a j else emit a
  | .ack t j x => recv i s t j fun a => if a.r = 2 then Maude.ack k a j x else emit a

theorem liftRecv (i : Nat) (s : Node) (t j : Nat) (f g : Node → Result)
    (rel : ∀ a, project (f a) = g (flip a)) :
    project (recv i s t j f) = recv i (flip s) t j g := by
  have eq : higher (flip s) t = flip (higher s t) := by
    unfold higher
    change (if s.t < t then _ else _) = _
    split <;> rfl
  simp only [recv,eq,show (flip s).t = s.t from rfl]
  split
  · rfl
  · apply rel

theorem local_simulation (i k : Nat) (s : Node) (e : Msg) :
    project (Shen.step i k s e) = Maude.step i k (flip s) (mirror e) := by
  cases e <;> simp only [Shen.step,Maude.step,mirror,show (flip s).r = s.r from rfl]
  · apply elect_ok
  · split <;> rfl
  · rfl
  · split
    · apply add_ok
    · rfl
  · apply liftRecv; intro a; apply request_ok
  · apply liftRecv; intro a; change _ = if a.r = 1 then _ else _
    split
    · apply grant_ok
    · rfl
  · apply liftRecv; intro a; apply merge_ok
  · apply liftRecv; intro a; change _ = if a.r = 2 then _ else _
    split
    · apply ack_ok
    · rfl
  · apply liftRecv; intro a; rfl

-- A voter map and an asynchronous pool. Arbitrary finite histories may
-- duplicate, lose, reorder and delay messages across any number of crashes.
structure World where
  nodes : Nat → Node
  pool : List Wire

def alpha (w : World) : World := ⟨fun i => flip (w.nodes i), w.pool.map out⟩

inductive Local : Msg → Prop where
  | timer : Local .timeout
  | beat : Local .beat
  | crash : Local .crash
  | input (v) : Local (.client v)

inductive Schedule (p : List Wire) (i : Nat) (e : Msg) (q : List Wire) : Prop where
  | localEv (h : Local e) (same : q = p) : Schedule p i e q
  | delivery (dst : Nat) (ok : dst = i ∨ dst = 0)
      (a b : List Wire) (src : p = a ++ (dst,e)::b)
      (left : q = a ++ b ∨ q = p) : Schedule p i e q

theorem schedule_sim {p q : List Wire} {i : Nat} {e : Msg}
    (h : Schedule p i e q) : Schedule (p.map out) i (mirror e) (q.map out) := by
  cases h with
  | localEv ev same =>
    apply Schedule.localEv _ (by rw [same])
    cases ev <;> constructor
  | delivery dst ok a b src left =>
    apply Schedule.delivery dst ok (a.map out) (b.map out)
    · simp [src,out]
    · rcases left with h | h
      · exact Or.inl (by rw [h,List.map_append])
      · exact Or.inr (by rw [h])

abbrev Reducer := Nat → Nat → Node → Msg → Result
def putNode (w : World) (i : Nat) (s : Node) (p : List Wire) : World :=
  ⟨fun j => if j = i then s else w.nodes j,p⟩

inductive Step (r : Reducer) (member : Nat → Prop) (k : Nat) : World → World → Prop where
  | fire {w : World} {i e p s sends}
      (voter : member i) (event : Schedule w.pool i e p)
      (run : r i k (w.nodes i) e = some (s,sends)) :
      Step r member k w (putNode w i s (sends ++ p))
  | loss (ns a x b) : Step r member k ⟨ns,a ++ x::b⟩ ⟨ns,a ++ b⟩

theorem forward {w w' : World} {member : Nat → Prop} {k : Nat}
    (h : Step Shen.step member k w w') :
    Step Maude.step member k (alpha w) (alpha w') := by
  cases h with
  | @fire w i e p s sends voter event run =>
    have sim := local_simulation i k (w.nodes i) e
    rw [run] at sim
    have go : Maude.step i k ((alpha w).nodes i) (mirror e) =
        some (flip s,sends.map out) := sim.symm
    have eq : alpha (putNode w i s (sends ++ p)) =
        putNode (alpha w) i (flip s) (sends.map out ++ p.map out) := by
      simp only [alpha,putNode,List.map_append]
      congr 1
      funext j
      split <;> rfl
    rw [eq]
    exact Step.fire voter (schedule_sim event) go
  | loss ns a x b =>
    simp only [alpha,List.map_append,List.map_cons]
    exact Step.loss _ _ _ _

inductive Trace (r : Reducer) (members : Nat → Prop) (k : Nat) : World → List World → Prop where
  | nil (s) : Trace r members k s []
  | cons {s t ts} : Step r members k s t → Trace r members k t ts →
      Trace r members k s (t::ts)

theorem unbounded {members : Nat → Prop} {k : Nat} {s : World} {ts : List World}
    (run : Trace Shen.step members k s ts) :
    Trace Maude.step members k (alpha s) (ts.map alpha) := by
  induction run with
  | nil => constructor
  | cons h _ ih => exact .cons (forward h) ih


-- One forward step for every adjacent pair of an infinite behavior.
theorem infinite_simulation (members : Nat → Prop) (k : Nat) (w : Nat → World)
    (run : ∀ n, Step Shen.step members k (w n) (w (n+1))) :
    ∀ n, Step Maude.step members k (alpha (w n)) (alpha (w (n+1))) :=
  fun n => forward (run n)

def Valid (s : Node) := s.c ≤ s.log.length
def ValidMessage : Msg → Prop
  | .append _ _ l c => c ≤ l.length
  | _ => True

def Protects (before : Node) (res : Result) : Prop :=
  match res with
  | none => True
  | some (s,_) => Valid s ∧ before.c ≤ s.c ∧
      s.log.take before.c = before.log.take before.c

theorem safe_recv (i : Nat) (s : Node) (t j : Nat) (f : Node → Result) (hs : Valid s)
    (h : ∀ a, Valid a → Protects a (f a)) : Protects s (recv i s t j f) := by
  simp only [recv,higher]
  split
  · exact ⟨hs, Nat.le_refl _,rfl⟩
  split
  · exact h {reset s with t := t, v := 0} hs
  · exact h s hs

theorem safe_add (i : Nat) (s : Node) (v : List Nat) (h : Valid s) :
    Protects s (Maude.add i s v) := by
  unfold Valid at h
  simp [Protects, Maude.add,broadcast,emit, Valid,List.take_append_of_le_length h]
  omega

theorem maude_prefix (i k : Nat) (s : Node) (e : Msg)
    (hs : Valid s) (he : ValidMessage e) :
    Protects s (Maude.step i k s e) := by
  cases e <;> simp only [Maude.step]
  · exact ⟨hs,Nat.le_refl _,rfl⟩
  · split <;> exact ⟨hs,Nat.le_refl _,rfl⟩
  · exact ⟨hs,Nat.le_refl _,rfl⟩
  · split
    · exact safe_add _ _ _ hs
    · exact ⟨hs,Nat.le_refl _,rfl⟩
  all_goals apply safe_recv _ _ _ _ _ hs; intro a ha
  · simp only [Maude.request]; split <;> exact ⟨ha,Nat.le_refl _,rfl⟩
  · split
    · simp only [Maude.grant]; split
      · exact ⟨ha,Nat.le_refl _,rfl⟩
      · exact safe_add _ _ _ ha
    · exact ⟨ha,Nat.le_refl _,rfl⟩
  · simp only [ValidMessage] at he
    unfold Valid at ha
    simp only [Maude.merge]
    split
    · rename_i h
      simp [Protects,Valid,emit,follow,reset]; omega
    · split
      · rename_i h
        simp [Protects,Valid,emit,follow,reset,h.2]; omega
      · trivial
  · split
    · simp only [Maude.ack,Maude.advance]
      split
      · rename_i h
        exact ⟨h.2.1,Nat.le_of_lt h.1,rfl⟩
      · exact ⟨ha,Nat.le_refl _,rfl⟩
    · exact ⟨ha,Nat.le_refl _,rfl⟩
  · exact ⟨ha,Nat.le_refl _,rfl⟩

theorem shen_prefix (i k : Nat) (s t : Node) (e : Msg) (sends : List Wire)
    (hs : Valid s) (he : ValidMessage e)
    (h : Shen.step i k s e = some (t,sends)) :
    Valid t ∧ s.c ≤ t.c ∧
      t.log.drop (t.log.length-s.c) = s.log.drop (s.log.length-s.c) := by
  have hm : ValidMessage (mirror e) := by cases e <;> simp_all [ValidMessage,mirror]
  have hv : Valid (flip s) := by simpa [Valid,flip] using hs
  have pf := maude_prefix i k (flip s) (mirror e) hv hm
  rw [← local_simulation, h] at pf
  simpa [Protects,project,flip,Valid,List.take_reverse] using pf


def SafeOutput (r : Result) : Prop :=
  match r with
  | none => True
  | some (_,sends) => ∀ x ∈ sends, ValidMessage x.2

theorem output_safe (i k : Nat) (s : Node) (e : Msg)
    (hs : Valid s) : SafeOutput (Maude.step i k s e) := by
  have recv_ok (t j : Nat) (f : Node → Result)
      (h : ∀ a, Valid a → SafeOutput (f a)) : SafeOutput (recv i s t j f) := by
    unfold recv
    split
    · simp [SafeOutput,emit,ValidMessage]
    · apply h
      unfold higher
      split <;> exact hs
  have added (a : Node) (v : List Nat) (ha : Valid a) : SafeOutput (Maude.add i a v) := by
    unfold Valid at ha
    simp [SafeOutput, Maude.add,broadcast,emit,ValidMessage]; omega
  cases e <;> simp only [Maude.step]
  · simp [SafeOutput,Maude.election,emit,ValidMessage]
  · split
    · simpa [Valid,SafeOutput,broadcast,emit,ValidMessage] using hs
    · simp [SafeOutput,emit]
  · simp [SafeOutput,emit]
  · split
    · exact added _ _ hs
    · simp [SafeOutput,emit]
  all_goals apply recv_ok; intro a ha
  · simp only [Maude.request]; split <;> simp [SafeOutput,emit,ValidMessage]
  · split
    · simp only [Maude.grant]; split
      · simp [SafeOutput,emit]
      · exact added _ _ ha
    · simp [SafeOutput,emit]
  · simp only [Maude.merge]
    split
    · simp [SafeOutput,emit,ValidMessage]
    · split <;> simp [SafeOutput,emit,ValidMessage]
  · split
    · simp only [Maude.ack,Maude.advance]
      split <;> simp [SafeOutput,emit]
    · simp [SafeOutput,emit]
  · simp [SafeOutput,emit]

def Good (w : World) := (∀ i, Valid (w.nodes i)) ∧ ∀ x ∈ w.pool, ValidMessage x.2
def committed (s : Node) := s.log.take s.c
def Extends (w w' : World) := ∀ i, committed (w.nodes i) <+: committed (w'.nodes i)

theorem stable {w w' : World} {member : Nat → Prop} {k : Nat}
    (h : Step Maude.step member k w w') (good : Good w) :
    Good w' ∧ Extends w w' := by
  cases h with
  | loss ns a x b =>
    obtain ⟨hv,hp⟩ := good
    simp only [List.mem_append,List.mem_cons] at hp
    refine ⟨⟨hv,?_⟩, fun i => List.prefix_refl _⟩
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hp y (.inl h)
    · exact hp y (.inr (.inr h))
  | @fire w i e p s sends voter event run =>
    obtain ⟨hv,hp⟩ := good
    have env : ValidMessage e ∧ (∀ x ∈ p, ValidMessage x.2) := by
      cases event with
      | localEv loc same => rw [same]; exact ⟨by cases loc <;> trivial,hp⟩
      | delivery dst _ a b src left =>
        have sub := hp
        rw [src] at sub
        refine ⟨sub (dst,e) (by simp),?_⟩
        rcases left with left | left
        · rw [left]; intro x hx; apply sub; simp at hx ⊢; grind
        · rw [left]; exact hp
    have safe := output_safe i k (w.nodes i) e (hv i)
    have pre := maude_prefix i k (w.nodes i) e (hv i) env.1
    rw [run] at safe pre
    obtain ⟨valid,le,same⟩ := pre
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j; simp only [putNode]; split
      · exact valid
      · exact hv j
    · intro x hx
      rcases List.mem_append.mp hx with hm | hm
      · exact safe x hm
      · exact env.2 x hm
    · intro j; simp only [putNode]
      by_cases eq : j = i
      · subst j
        rw [ite_eq_left rfl]
        unfold committed
        rw [List.prefix_iff_eq_take,List.length_take,Nat.min_eq_left (hv i),
          List.take_take,Nat.min_eq_left le,same]
      · rw [ite_eq_right eq]; exact List.prefix_refl _

theorem history_prefix {members : Nat → Prop} {k : Nat} {s : World} {ts : List World}
    (run : Trace Shen.step members k s ts) (init : Good (alpha s)) :
    ∀ w ∈ ts, Good (alpha w) ∧ Extends (alpha s) (alpha w) := by
  induction run with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨g,ext⟩ := stable (forward h) init
    intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact ⟨g,ext⟩
    · obtain ⟨g',later⟩ := ih g w mem
      exact ⟨g',fun i => (ext i).trans (later i)⟩

#print axioms local_simulation
#print axioms unbounded
#print axioms infinite_simulation
#print axioms shen_prefix
#print axioms history_prefix
end Atlas
