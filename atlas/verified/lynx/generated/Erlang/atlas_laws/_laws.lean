module

public import Lynx
import Lynx.Runner.Elab
public import Atlas
public import Erlang.atlas_laws
meta import Atlas
meta import Erlang.atlas_laws

@[expose] public section

set_option maxHeartbeats 4000000

set_option maxRecDepth 5000

namespace Erlang.atlas_laws._laws

theorem «replace/3» (x : Lynx.Term) (y : Lynx.Term) (z : Lynx.Term)
    (canonical_x : Lynx.Term.Canonical x) (canonical_y : Lynx.Term.Canonical y)
    (canonical_z : Lynx.Term.Canonical z) : «replace_ok/3» x y z = Except.ok Lynx.Term.true := by
  simp [«replace_ok/3», atlas_log.«patch/4», lists.«nthtail/2», lists.«nth/2», lists.«nth_1/2», lists.«split/2», lists.«split/3», Lynx.Term.list, erlang.«and/2», Lynx.Except.tryWith, erlang.«++/2», lists.«reverse/2»]

theorem «suffix/2» (x : Lynx.Term) (y : Lynx.Term) (canonical_x : Lynx.Term.Canonical x)
    (canonical_y : Lynx.Term.Canonical y) : «suffix_ok/2» x y = Except.ok Lynx.Term.true := by
  simp [«suffix_ok/2», atlas_log.«suffix/3», lists.«nthtail/2», lists.«nth/2», lists.«nth_1/2», lists.«split/2», lists.«split/3», Lynx.Term.list, erlang.«and/2», Lynx.Except.tryWith, erlang.«++/2», lists.«reverse/2»]

theorem «matches/2» (x : Lynx.Term) (y : Lynx.Term) (canonical_x : Lynx.Term.Canonical x)
    (canonical_y : Lynx.Term.Canonical y) : «matches_ok/2» x y = Except.ok Lynx.Term.true := by
  simp [«matches_ok/2», atlas_log.«matches/4», lists.«nthtail/2», lists.«nth/2», lists.«nth_1/2», lists.«split/2», lists.«split/3», Lynx.Term.list, erlang.«and/2», Lynx.Except.tryWith, erlang.«++/2», lists.«reverse/2», erlang.«hd/1»]

theorem «preserves/3» (x : Lynx.Term) (y : Lynx.Term) (z : Lynx.Term)
    (canonical_x : Lynx.Term.Canonical x) (canonical_y : Lynx.Term.Canonical y)
    (canonical_z : Lynx.Term.Canonical z) : «preserves_ok/3» x y z = Except.ok Lynx.Term.true := by
  simp [«preserves_ok/3», atlas_log.«preserves/5», lists.«nthtail/2», lists.«nth/2», lists.«nth_1/2», lists.«split/2», lists.«split/3», Lynx.Term.list, erlang.«and/2», Lynx.Except.tryWith, erlang.«++/2», lists.«reverse/2»]

theorem «zero/2» (x : Lynx.Term) (y : Lynx.Term) (canonical_x : Lynx.Term.Canonical x)
    (canonical_y : Lynx.Term.Canonical y) : «zero_ok/2» x y = Except.ok Lynx.Term.true := by
  simp [«zero_ok/2», atlas_log.«matches/4», lists.«nthtail/2», lists.«nth/2», lists.«nth_1/2», lists.«split/2», lists.«split/3», Lynx.Term.list, erlang.«and/2», Lynx.Except.tryWith, erlang.«++/2», lists.«reverse/2»]

theorem «plan/2» (a : Lynx.Term) (b : Lynx.Term) (canonical_a : Lynx.Term.Canonical a)
    (canonical_b : Lynx.Term.Canonical b) : «plan_ok/2» a b = Except.ok Lynx.Term.true := by
  simp only [«plan_ok/2»,atlas_effects.«plan/2»,erlang.«=:=/2_comm» b a]
  simp [«plan_ok/2»,atlas_effects.«plan/2»,erlang.«=:=/2», Lynx.Term.equalExact_eq_decide]
  split <;> simp_all

theorem «release/1» (x : Lynx.Term) (canonical_x : Lynx.Term.Canonical x) :
    «release_ok/1» x = Except.ok Lynx.Term.true := by
  simp [«release_ok/1», atlas_effects.«release/2»]

theorem «fail/2» (x : Lynx.Term) (y : Lynx.Term) (canonical_x : Lynx.Term.Canonical x)
    (canonical_y : Lynx.Term.Canonical y) : «fail_ok/2» x y = Except.ok Lynx.Term.true := by
  simp [«fail_ok/2», atlas_effects.«release/2»]

theorem «frame/3» (a : Lynx.Term) (b : Lynx.Term) (x : Lynx.Term)
    (canonical_a : Lynx.Term.Canonical a) (canonical_b : Lynx.Term.Canonical b)
    (canonical_x : Lynx.Term.Canonical x) : «frame_ok/3» a b x = Except.ok Lynx.Term.true := by
  simp [«frame_ok/3»,atlas_effects.«frame/3»,erlang.«=:=/2», Lynx.Term.equalExact_eq_decide]
  split <;> simp_all

theorem «queue/1» (n : Lynx.Term) (canonical_n : Lynx.Term.Canonical n)
    (requires : «queue_requires/1» n = Except.ok Lynx.Term.true) :
    «queue_ok/1» n = Except.ok Lynx.Term.true := by
  cases n <;> simp [«queue_requires/1»,erlang.«is_integer/1»] at requires
  rename_i a
  have bound : a ≤ 31 ↔ a < 32 := by omega
  by_cases lo : 0 ≤ a <;> by_cases hi : a < 32 <;>
    simp [«queue_ok/1», atlas_effects.«admit/1», erlang.«and/2», Lynx.Except.tryWith, bound,lo,hi]

end Erlang.atlas_laws._laws
