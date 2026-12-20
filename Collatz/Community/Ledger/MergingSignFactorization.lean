import Mathlib

/-!
Corrected merging sign factorization (s, t possibly unequal).

Abstract exact arithmetic only. For `phi ∈ {2, 2/3}`, `W0 > 0`,
`s, t ≥ 1`, and an arbitrary real `K` (in the application
`K = m - alpha * (rho - 1) / (phi - 1)`), define

  deltaR = -W0 * (phi^s - 1) * K
  deltaL = W0 * phi^s * (phi^t - 1) * K

Then `deltaR * deltaL ≤ 0`, hence `min deltaR deltaL ≤ 0`.
The same-s antisymmetry `deltaL = -deltaR` does not extend to
`s ≠ t`; an explicit unequal example is included.
No census data and no instantiation are asserted.
-/

namespace MergingSignFactorization

/-- Right merge-direction change. -/
def deltaR (W0 phi K : ℝ) (s : ℕ) : ℝ :=
  -W0 * (phi ^ s - 1) * K

/-- Left merge-direction change. -/
def deltaL (W0 phi K : ℝ) (s t : ℕ) : ℝ :=
  W0 * phi ^ s * (phi ^ t - 1) * K

/-- For `phi ∈ {2, 2/3}`, the factors `phi^s - 1` and `phi^t - 1`
have the same sign (both nonnegative for `phi = 2`, both
nonpositive for `phi = 2/3`), so their product is nonnegative. -/
theorem pow_sub_one_mul_nonneg {phi : ℝ} (hphi : phi = 2 ∨ phi = 2 / 3)
    (s t : ℕ) : 0 ≤ (phi ^ s - 1) * (phi ^ t - 1) := by
  rcases hphi with rfl | rfl
  · have hs : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have ht : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    exact mul_nonneg (by linarith) (by linarith)
  · have hs : (2 / 3 : ℝ) ^ s ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have ht : (2 / 3 : ℝ) ^ t ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have h := mul_nonneg (show (0 : ℝ) ≤ 1 - (2 / 3) ^ s by linarith)
      (show (0 : ℝ) ≤ 1 - (2 / 3) ^ t by linarith)
    have heq : ((2 / 3 : ℝ) ^ s - 1) * ((2 / 3) ^ t - 1)
        = (1 - (2 / 3) ^ s) * (1 - (2 / 3) ^ t) := by ring
    rw [heq]
    exact h

/-- Exact factorization of the product of the two merge changes. -/
theorem product_eq (W0 phi K : ℝ) (s t : ℕ) :
    deltaR W0 phi K s * deltaL W0 phi K s t
      = -(W0 ^ 2 * phi ^ s * ((phi ^ s - 1) * (phi ^ t - 1)) * K ^ 2) := by
  unfold deltaR deltaL
  ring

/-- The corrected sign statement: the two merge-direction changes
have nonpositive product, for possibly unequal block lengths. -/
theorem product_nonpos {W0 phi K : ℝ} (hW0 : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (_ht : 1 ≤ t) :
    deltaR W0 phi K s * deltaL W0 phi K s t ≤ 0 := by
  rw [product_eq]
  have hphi_pos : 0 < phi := by rcases hphi with rfl | rfl <;> norm_num
  have h1 : 0 ≤ W0 ^ 2 := sq_nonneg W0
  have h2 : 0 ≤ phi ^ s := pow_nonneg hphi_pos.le s
  have h3 : 0 ≤ (phi ^ s - 1) * (phi ^ t - 1) :=
    pow_sub_one_mul_nonneg hphi s t
  have h4 : 0 ≤ K ^ 2 := sq_nonneg K
  have hprod : 0 ≤ W0 ^ 2 * phi ^ s * ((phi ^ s - 1) * (phi ^ t - 1)) * K ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
  linarith

/-- Hence at least one merge direction does not increase the value. -/
theorem min_nonpos {W0 phi K : ℝ} (hW0 : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    min (deltaR W0 phi K s) (deltaL W0 phi K s t) ≤ 0 := by
  have hprod : deltaR W0 phi K s * deltaL W0 phi K s t ≤ 0 :=
    product_nonpos (K := K) hW0 hphi hs ht
  by_contra h
  push Not at h
  have hR : 0 < deltaR W0 phi K s := lt_of_lt_of_le h (min_le_left _ _)
  have hL : 0 < deltaL W0 phi K s t := lt_of_lt_of_le h (min_le_right _ _)
  have := mul_pos hR hL
  linarith

/-- The same-s antisymmetry does not extend to unequal lengths:
with `W0 = K = 1`, `phi = 2/3`, `s = 1`, `t = 2`, one has
`deltaR = 1/3` and `deltaL = -10/27 ≠ -1/3`. -/
theorem antisymmetry_fails_unequal :
    deltaL 1 (2 / 3) 1 1 2 ≠ -deltaR 1 (2 / 3) 1 1 := by
  unfold deltaR deltaL
  norm_num

/-- The explicit values in the unequal example. -/
theorem unequal_example_values :
    deltaR 1 (2 / 3) 1 1 = 1 / 3 ∧ deltaL 1 (2 / 3) 1 1 2 = -10 / 27 := by
  refine ⟨?_, ?_⟩
  · unfold deltaR; norm_num
  · unfold deltaL; norm_num

end MergingSignFactorization
