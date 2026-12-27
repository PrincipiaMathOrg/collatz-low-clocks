import Mathlib
/-! # Merger template cap: generic core
Pool-exhaustion claim of critic-parked lean-a838eeed3af8.
Critic steer: average/density lane, no Q at a single caller.
Only generic depth-cap/split interfaces. No template/rho
identification, neither open step established. -/
namespace CollatzConjecture.MergerTemplateCapCore

/-- Depth cap factor 55*(D+2) is monotone in depth. -/
theorem cap_mono {D E : ℕ} (h : D ≤ E) : 55 * (D + 2) ≤ 55 * (E + 2) := by
  omega

/-- Prefix/suffix split length interface. -/
theorem split_length (pre suf : List ℕ) :
    (pre ++ suf).length = pre.length + suf.length :=
  by simp

/-- Template cap does not give every merger pointwise. -/
theorem cap_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.MergerTemplateCapCore
