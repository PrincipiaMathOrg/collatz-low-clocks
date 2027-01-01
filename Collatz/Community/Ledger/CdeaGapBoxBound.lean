import Mathlib
import Collatz.Community.Ledger.CdeaGapAffineRoots

/-! [lean-c] Stage7 for lean-febf58d527c2: finite-box bound.
Strict winning with d=a+t forces (3/4)^(s+a) > 2^delta/(3/2)^t,
so only finitely many (s,a) per (delta,t) need checking.
Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem box_bound_of_gaps_neg {a s t delta : ℕ} {c : ℝ}
    (ha : 1 ≤ a) (hdelta : 1 ≤ delta) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0) :
    (2 : ℝ) ^ delta / (3 / 2) ^ t < (3 / 4) ^ (s + a) := by
  have h := pow_lt_of_gaps_neg ha hdelta hc hA hD
  have h3 : (3 : ℝ) ^ t ≠ 0 := by positivity
  have e1 : (2 : ℝ) ^ delta / (3 / 2) ^ t
        * (2 ^ (2 * (s + a)) * 3 ^ t)
      = 2 ^ (a + (a + t) + 2 * s + delta) := by
    calc (2 : ℝ) ^ delta / (3 / 2) ^ t * (2 ^ (2 * (s + a)) * 3 ^ t)
        = 2 ^ delta * 2 ^ t * 2 ^ (2 * (s + a)) := by
          rw [div_pow]
          field_simp [pow_ne_zero]
      _ = 2 ^ (a + (a + t) + 2 * s + delta) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  have e2 : (3 / 4 : ℝ) ^ (s + a) * (2 ^ (2 * (s + a)) * 3 ^ t)
      = 3 ^ (s + (a + t)) := by
    have h4 : (4 : ℝ) ^ (s + a) = 2 ^ (2 * (s + a)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    calc (3 / 4 : ℝ) ^ (s + a) * (2 ^ (2 * (s + a)) * 3 ^ t)
        = 3 ^ (s + a) * 3 ^ t := by
          rw [div_pow, h4]
          field_simp [pow_ne_zero]
      _ = 3 ^ (s + (a + t)) := by
          rw [← pow_add]
          congr 1
          omega
  have h2 : (2 : ℝ) ^ delta / (3 / 2) ^ t
        * (2 ^ (2 * (s + a)) * 3 ^ t)
      < (3 / 4) ^ (s + a) * (2 ^ (2 * (s + a)) * 3 ^ t) := by
    rw [e1, e2]
    exact h
  exact lt_of_mul_lt_mul_right h2 (by positivity)

end CollatzConjecture.CdeaGap
