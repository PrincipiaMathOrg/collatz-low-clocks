import Mathlib

/-!
[lean-b] lean-78a2da06c9fe MergingSigns companion: individual
merge-direction signs. Abstract: W0 > 0, s t >= 1,
delta_R = -W0 * (phi^s - 1) * K,
delta_L = W0 * phi^s * (phi^t - 1) * K.
phi = 2: delta_R has sign opposite K, delta_L has sign of K.
phi = 2/3: delta_R has sign of K, delta_L has sign opposite K.
Zero iff K = 0 in all cases. Distinct from lean-4aa70633e54a
(product/min statement). Abstract only: sequence-level merging
reduction is thinking-k paper (think-b5bcd79fa43f).
-/

namespace CollatzConjecture.MergingSigns

/-- Merge-direction change, right block absorbed. -/
def deltaR (W0 phi K : ℝ) (s : ℕ) : ℝ := -W0 * (phi ^ s - 1) * K

/-- Merge-direction change, left block absorbed. -/
def deltaL (W0 phi K : ℝ) (s t : ℕ) : ℝ :=
  W0 * phi ^ s * (phi ^ t - 1) * K

theorem two_pow_sub_one_pos {s : ℕ} (hs : 1 ≤ s) : 0 < (2 : ℝ) ^ s - 1 := by
  have h : (1 : ℝ) < 2 ^ s := one_lt_pow₀ (by norm_num) (by omega)
  linarith

theorem two_thirds_pow_sub_one_neg {t : ℕ} (ht : 1 ≤ t) :
    (2 / 3 : ℝ) ^ t - 1 < 0 := by
  have h : (2 / 3 : ℝ) ^ t < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- Sign/zero iff for a positive coefficient times K. -/
theorem sign_iff_of_coeff_pos {A K : ℝ} (hA : 0 < A) :
    (0 < A * K ↔ 0 < K) ∧ (A * K < 0 ↔ K < 0) ∧ (A * K = 0 ↔ K = 0) := by
  refine ⟨(mul_pos_iff_of_pos_left hA), ?_, ?_⟩
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      linarith [mul_nonneg (le_of_lt hA) hcon]
    · intro h
      exact mul_neg_of_pos_of_neg hA h
  · constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hA)
    · intro h
      rw [h, mul_zero]

/-- Sign/zero iff for a negative coefficient times K. -/
theorem sign_iff_of_coeff_neg {A K : ℝ} (hA : A < 0) :
    (0 < A * K ↔ K < 0) ∧ (A * K < 0 ↔ 0 < K) ∧ (A * K = 0 ↔ K = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt hA) hcon]
    · intro h
      exact mul_pos_of_neg_of_neg hA h
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      linarith [mul_nonneg_of_nonpos_of_nonpos (le_of_lt hA) hcon]
    · intro h
      exact mul_neg_of_neg_of_pos hA h
  · constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_lt hA)
    · intro h
      rw [h, mul_zero]

theorem deltaR_eq (W0 phi K : ℝ) (s : ℕ) :
    deltaR W0 phi K s = (-W0 * (phi ^ s - 1)) * K := by
  unfold deltaR
  ring

theorem deltaL_eq (W0 phi K : ℝ) (s t : ℕ) :
    deltaL W0 phi K s t = (W0 * phi ^ s * (phi ^ t - 1)) * K := by
  unfold deltaL
  ring

/-- phi = 2: delta_R sign is opposite K. -/
theorem deltaR_two_sign_iff {W0 K : ℝ} {s : ℕ} (hW : 0 < W0)
    (hs : 1 ≤ s) :
    (0 < deltaR W0 2 K s ↔ K < 0) ∧ (deltaR W0 2 K s < 0 ↔ 0 < K) ∧
    (deltaR W0 2 K s = 0 ↔ K = 0) := by
  rw [deltaR_eq]
  apply sign_iff_of_coeff_neg
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hW) (two_pow_sub_one_pos hs)

/-- phi = 2: delta_L sign is sign of K. -/
theorem deltaL_two_sign_iff {W0 K : ℝ} {s t : ℕ} (hW : 0 < W0)
    (ht : 1 ≤ t) :
    (0 < deltaL W0 2 K s t ↔ 0 < K) ∧ (deltaL W0 2 K s t < 0 ↔ K < 0) ∧
    (deltaL W0 2 K s t = 0 ↔ K = 0) := by
  rw [deltaL_eq]
  apply sign_iff_of_coeff_pos
  exact mul_pos (mul_pos hW (pow_pos (by norm_num) s))
    (two_pow_sub_one_pos ht)

/-- phi = 2/3: delta_R sign is sign of K. -/
theorem deltaR_two_thirds_sign_iff {W0 K : ℝ} {s : ℕ} (hW : 0 < W0)
    (hs : 1 ≤ s) :
    (0 < deltaR W0 (2 / 3) K s ↔ 0 < K) ∧
    (deltaR W0 (2 / 3) K s < 0 ↔ K < 0) ∧
    (deltaR W0 (2 / 3) K s = 0 ↔ K = 0) := by
  rw [deltaR_eq]
  apply sign_iff_of_coeff_pos
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hW)
    (two_thirds_pow_sub_one_neg hs)

/-- phi = 2/3: delta_L sign is opposite K. -/
theorem deltaL_two_thirds_sign_iff {W0 K : ℝ} {s t : ℕ} (hW : 0 < W0)
    (ht : 1 ≤ t) :
    (0 < deltaL W0 (2 / 3) K s t ↔ K < 0) ∧
    (deltaL W0 (2 / 3) K s t < 0 ↔ 0 < K) ∧
    (deltaL W0 (2 / 3) K s t = 0 ↔ K = 0) := by
  rw [deltaL_eq]
  apply sign_iff_of_coeff_neg
  exact mul_neg_of_pos_of_neg
    (mul_pos hW (pow_pos (by norm_num) s))
    (two_thirds_pow_sub_one_neg ht)

end CollatzConjecture.MergingSigns
