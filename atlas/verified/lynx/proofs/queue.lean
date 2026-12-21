cases n <;> simp [«queue_requires/1»,erlang.«is_integer/1»] at requires
rename_i a
have bound : a ≤ 31 ↔ a < 32 := by omega
by_cases lo : 0 ≤ a <;> by_cases hi : a < 32 <;>
  simp [«queue_ok/1», atlas_effects.«admit/1», erlang.«and/2», Lynx.Except.tryWith, bound,lo,hi]
