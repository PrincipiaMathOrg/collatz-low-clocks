import Mathlib

/-! # Arithmetic thresholds for sign reversals in a normalized dimer window -/

namespace CollatzConjecture

/-- The two lifted endpoint numerators on a sign reversal are nonzero multiples
    of 64. A positive multiplier preserves the input sign, so a forcing of
    either sign must have magnitude greater than 64 to reach the other side. -/
theorem dimerWindowReversal_four_le
    {t : ℕ} {c : ℚ} {x y : ℤ} (hc : 0 < c)
    (hsign : (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0))
    (hstep :
      (64 : ℚ) * y = c * (64 * x) + ((9 : ℚ) ^ t - 8 ^ t) / 4 ∨
      (64 : ℚ) * y = c * (64 * x) - ((9 : ℚ) ^ t - 8 ^ t) / 4) :
    4 ≤ t := by
  by_contra h
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have hg : (-217 : ℚ) ≤ 9 ^ t - 8 ^ t ∧ (9 : ℚ) ^ t - 8 ^ t ≤ 217 := by
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  rcases hsign with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx' : (64 : ℚ) * (x : ℚ) < 0 := by
      have hq : (x : ℚ) < 0 := by exact_mod_cast hx
      exact mul_neg_of_pos_of_neg (by norm_num) hq
    have hy' : (1 : ℚ) ≤ (y : ℚ) := by
      exact_mod_cast (show (1 : ℤ) ≤ y by omega)
    have hcx := mul_neg_of_pos_of_neg hc hx'
    rcases hstep with hstep | hstep <;> linarith [hg.1, hg.2]
  · have hx' : 0 < (64 : ℚ) * (x : ℚ) := by
      have hq : 0 < (x : ℚ) := by exact_mod_cast hx
      exact mul_pos (by norm_num) hq
    have hy' : (y : ℚ) ≤ (-1 : ℚ) := by
      exact_mod_cast (show y ≤ (-1 : ℤ) by omega)
    have hcx := mul_pos hc hx'
    rcases hstep with hstep | hstep <;> linarith [hg.1, hg.2]

/-- Clearing the exact binary and ternary endpoint residues rules out all
    three remaining small gaps beyond the elementary sign threshold. -/
theorem dimerWindowReversal_seven_le_of_residues
    {t r s u v : ℕ} (ht : 4 ≤ t) (hr₀ : 2 ≤ r) (hr₁ : r ≤ 3)
    (hs₀ : 2 ≤ s) (hs₁ : s ≤ 3) (hu : 0 < u) (hv : 0 < v)
    (hv₄ : v % 4 = 1) (hu₃ : u % 3 = if (t - r) % 2 = 0 then 1 else 2)
    (hgap : 9 ^ t = 8 ^ t + 3 ^ (2 * r + 1) * u + 2 ^ (3 * s + 2) * v) :
    7 ≤ t := by
  by_contra! h
  interval_cases t <;> interval_cases r <;> interval_cases s <;>
    norm_num at * <;> omega

#print axioms dimerWindowReversal_four_le
#print axioms dimerWindowReversal_seven_le_of_residues

end CollatzConjecture
