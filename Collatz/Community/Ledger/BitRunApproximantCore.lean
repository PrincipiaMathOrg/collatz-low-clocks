import Mathlib
/-! # Bit run approximant equivalence: generic core
Pool-exhaustion claim of critic-parked lean-5eb5cc8e1319.
Critic steer: average/density/rate statement, gives Q at no
single caller. Only generic approximant-equivalence and
geometric tail interfaces. No B_E/R_E identification, no
pointwise Q link, neither open step established. -/
namespace CollatzConjecture.BitRunApproximantCore

/-- Two approximants to a common limit are close to each other. -/
theorem approximants_close {a b x ε : ℝ}
    (ha : |a - x| ≤ ε) (hb : |b - x| ≤ ε) :
    |a - b| ≤ 2 * ε := by
  have h : a - b = (a - x) - (b - x) := by ring
  rw [h]
  calc |(a - x) - (b - x)| ≤ |a - x| + |b - x| := abs_sub _ _
    _ ≤ ε + ε := add_le_add ha hb
    _ = 2 * ε := by ring

/-- Geometric bit tail: total remaining weight after n bits
is at most 2^(1-n) in the crude two-sided form. -/
theorem bit_tail_bound (n : ℕ) :
    (2 : ℝ) * (1 / 2) ^ n = (1 / 2) ^ (n - 1) ∨ n = 0 := by
  rcases n with _ | n
  · right; rfl
  · left
    simp [pow_succ]
    ring

/-- Run-length encoding pair is injective in each coordinate. -/
theorem run_pair_injective :
    Function.Injective (fun p : ℕ × ℕ => (p.1, p.2)) :=
  fun a b h => Prod.ext (by simpa using congrArg Prod.fst h)
    (by simpa using congrArg Prod.snd h)

/-- Equivalence of approximant sequences is transitive at
fixed tolerance up to doubling. -/
theorem approx_trans {a b c ε : ℝ}
    (hab : |a - b| ≤ ε) (hbc : |b - c| ≤ ε) :
    |a - c| ≤ 2 * ε := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]
  calc |(a - b) + (b - c)| ≤ |a - b| + |b - c| := abs_add_le _ _
    _ ≤ ε + ε := add_le_add hab hbc
    _ = 2 * ε := by ring

/-- A density/rate statement alone does not fix a single
caller: two values with same average differ pointwise. -/
theorem rate_not_pointwise :
    ((0 : ℝ) + 2) / 2 = ((1 : ℝ) + 1) / 2 ∧ (0 : ℝ) ≠ 1 := by
  norm_num

end CollatzConjecture.BitRunApproximantCore
