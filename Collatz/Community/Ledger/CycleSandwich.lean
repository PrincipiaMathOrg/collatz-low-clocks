import Mathlib
import Collatz.Community.Ledger.RatioLower

/-!
# Two-sided cycle sandwich in natural numbers

`nat_lower`: a positive cycle with orbit `≤ M` has `(3M+1)^K ≤ M^K 2^p`.
`exists_large`: hence if `M^K 2^p < (3M+1)^K`, some element of a positive cycle (period `p`,
`K` odd steps) exceeds `M`. With `CycleCriterion.nat_upper` (orbit `≥ N`:
`N^K 2^p ≤ (3N+1)^K`) this is the natural-number form of `(3+1/max)^K ≤ 2^p ≤ (3+1/min)^K`.
-/

namespace CollatzConjecture.CycleSandwich


open CollatzConjecture.SignedPrefixGate

theorem nat_lower (M : ℕ) (hM : 1 ≤ M) {p x : ℕ} (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) (horb : ∀ i < p, shortcutStep^[i] x ≤ M) :
    (3 * M + 1) ^ oddCount p x ≤ M ^ oddCount p x * 2 ^ p := by
  have hlo := RatioLower.cycle_lower M hM hx0 hx horb
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (3 + 1 / (M : ℝ)) * M = 3 * M + 1 := by field_simp
  have h2 : (3 * (M : ℝ) + 1) ^ oddCount p x ≤ (M : ℝ) ^ oddCount p x * 2 ^ p := by
    rw [← e, mul_pow, mul_comm ((3 + 1 / (M : ℝ)) ^ oddCount p x)]
    exact mul_le_mul_of_nonneg_left hlo (by positivity)
  exact_mod_cast h2

theorem exists_large (M : ℕ) (hM : 1 ≤ M) {p x : ℕ} (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x)
    (hcrit : M ^ oddCount p x * 2 ^ p < (3 * M + 1) ^ oddCount p x) :
    ∃ i < p, M < shortcutStep^[i] x := by
  by_contra h
  push_neg at h
  have := nat_lower M hM hx0 hx h
  omega

end CollatzConjecture.CycleSandwich
