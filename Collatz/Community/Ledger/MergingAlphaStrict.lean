import Mathlib

/-!
[lean-b] MergingAlphaStrict: strict companion to MergingSigns
(lean-78a2da06c9fe) and MergingSignFactorization
(lean-4aa70633e54a, product_nonpos/min_nonpos only).
Abstract exact arithmetic: W0 > 0, phi in {2, 2/3}, s t >= 1,
delta_R = -W0 * (phi^s - 1) * K,
delta_L = W0 * phi^s * (phi^t - 1) * K.
One merge direction strictly improves (min < 0) iff K != 0.
Abstract only: sequence-level merging reduction is thinking-k
paper think-b5bcd79fa43f.
-/

namespace CollatzConjecture.MergingAlphaStrict

/-- Merge-direction change, right block absorbed. -/
def deltaR (W0 phi K : ℝ) (s : ℕ) : ℝ := -W0 * (phi ^ s - 1) * K

/-- Merge-direction change, left block absorbed. -/
def deltaL (W0 phi K : ℝ) (s t : ℕ) : ℝ :=
  W0 * phi ^ s * (phi ^ t - 1) * K

theorem prod_eq (W0 phi K : ℝ) (s t : ℕ) :
    deltaR W0 phi K s * deltaL W0 phi K s t
      = -(W0 ^ 2 * phi ^ s * ((phi ^ s - 1) * (phi ^ t - 1)) * K ^ 2) := by
  unfold deltaR deltaL
  ring

theorem factor_prod_pos {phi : ℝ} (hphi : phi = 2 ∨ phi = 2 / 3)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < (phi ^ s - 1) * (phi ^ t - 1) := by
  rcases hphi with rfl | rfl
  · apply mul_pos <;> linarith [one_lt_pow₀ (show (1:ℝ) < 2 by norm_num)
      (show s ≠ 0 by omega), one_lt_pow₀ (show (1:ℝ) < 2 by norm_num)
      (show t ≠ 0 by omega)]
  · apply mul_pos_of_neg_of_neg <;>
      linarith [pow_lt_one₀ (show (0:ℝ) ≤ 2 / 3 by norm_num)
        (show (2:ℝ) / 3 < 1 by norm_num) (show s ≠ 0 by omega),
        pow_lt_one₀ (show (0:ℝ) ≤ 2 / 3 by norm_num)
        (show (2:ℝ) / 3 < 1 by norm_num) (show t ≠ 0 by omega)]

theorem phi_pow_pos {phi : ℝ} (hphi : phi = 2 ∨ phi = 2 / 3) (s : ℕ) :
    0 < phi ^ s := by
  rcases hphi with rfl | rfl
  · exact pow_pos (by norm_num) s
  · exact pow_pos (by norm_num) s

/-- The positive coefficient in the product factorization. -/
theorem coeff_pos {W0 phi : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < W0 ^ 2 * phi ^ s * ((phi ^ s - 1) * (phi ^ t - 1)) :=
  mul_pos (mul_pos (sq_pos_of_pos hW) (phi_pow_pos hphi s))
    (factor_prod_pos hphi hs ht)

theorem prod_lt_zero_iff {W0 phi K : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    deltaR W0 phi K s * deltaL W0 phi K s t < 0 ↔ K ≠ 0 := by
  rw [prod_eq]
  constructor
  · intro h hK
    rw [hK] at h
    simp at h
  · intro hK
    have hc := coeff_pos hW hphi hs ht
    have hK2 : 0 < K ^ 2 := sq_pos_of_ne_zero hK
    linarith [mul_pos hc hK2]

theorem prod_eq_zero_iff {W0 phi K : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    deltaR W0 phi K s * deltaL W0 phi K s t = 0 ↔ K = 0 := by
  constructor
  · intro h
    by_contra hK
    exact ne_of_lt ((prod_lt_zero_iff hW hphi hs ht).mpr hK) h
  · intro hK
    rw [hK]
    unfold deltaR
    simp

theorem both_eq_zero_iff {W0 phi K : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (deltaR W0 phi K s = 0 ∧ deltaL W0 phi K s t = 0) ↔ K = 0 := by
  constructor
  · rintro ⟨hR, -⟩
    by_contra hK
    have hprod := (prod_lt_zero_iff hW hphi hs ht).mpr hK
    rw [hR] at hprod
    simp at hprod
  · intro hK
    rw [hK]
    unfold deltaR deltaL
    simp

theorem min_lt_zero_iff {W0 phi K : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    min (deltaR W0 phi K s) (deltaL W0 phi K s t) < 0 ↔ K ≠ 0 := by
  constructor
  · intro h hK
    rw [hK] at h
    unfold deltaR deltaL at h
    simp at h
  · intro hK
    have hprod := (prod_lt_zero_iff hW hphi hs ht).mpr hK
    rcases lt_or_gt_of_ne (fun hR : deltaR W0 phi K s = 0 =>
      by rw [hR] at hprod; simp at hprod) with hR | hR
    · exact lt_of_le_of_lt (min_le_left _ _) hR
    · have hL : deltaL W0 phi K s t < 0 := by
        by_contra hL
        push_neg at hL
        exact not_lt.mpr (mul_nonneg (le_of_lt hR) hL) hprod
      exact lt_of_le_of_lt (min_le_right _ _) hL

theorem max_pos_iff {W0 phi K : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    0 < max (deltaR W0 phi K s) (deltaL W0 phi K s t) ↔ K ≠ 0 := by
  constructor
  · intro h hK
    rw [hK] at h
    unfold deltaR deltaL at h
    simp at h
  · intro hK
    have hprod := (prod_lt_zero_iff hW hphi hs ht).mpr hK
    rcases lt_or_gt_of_ne (fun hR : deltaR W0 phi K s = 0 =>
      by rw [hR] at hprod; simp at hprod) with hR | hR
    · have hL : 0 < deltaL W0 phi K s t := by
        by_contra hL
        push_neg at hL
        exact not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hR) hL)
          hprod
      exact lt_of_lt_of_le hL (le_max_right _ _)
    · exact lt_of_lt_of_le hR (le_max_left _ _)


theorem k_ne_zero_iff (alpha m rho phi : ℝ) :
    m - alpha * (rho - 1) / (phi - 1) ≠ 0 ↔
      m ≠ alpha * (rho - 1) / (phi - 1) := by
  constructor
  · intro h hm
    exact h (by rw [hm, sub_self])
  · intro h hm
    exact h (sub_eq_zero.mp hm)

theorem min_lt_zero_alpha_iff {W0 phi alpha m rho : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    min (deltaR W0 phi (m - alpha * (rho - 1) / (phi - 1)) s)
        (deltaL W0 phi (m - alpha * (rho - 1) / (phi - 1)) s t) < 0 ↔
      m ≠ alpha * (rho - 1) / (phi - 1) :=
  Iff.trans (min_lt_zero_iff hW hphi hs ht) (k_ne_zero_iff alpha m rho phi)

theorem prod_lt_zero_alpha_iff {W0 phi alpha m rho : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    deltaR W0 phi (m - alpha * (rho - 1) / (phi - 1)) s
        * deltaL W0 phi (m - alpha * (rho - 1) / (phi - 1)) s t < 0 ↔
      m ≠ alpha * (rho - 1) / (phi - 1) :=
  Iff.trans (prod_lt_zero_iff hW hphi hs ht) (k_ne_zero_iff alpha m rho phi)

theorem both_eq_zero_alpha_iff {W0 phi alpha m rho : ℝ} (hW : 0 < W0)
    (hphi : phi = 2 ∨ phi = 2 / 3) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (deltaR W0 phi (m - alpha * (rho - 1) / (phi - 1)) s = 0 ∧
      deltaL W0 phi (m - alpha * (rho - 1) / (phi - 1)) s t = 0) ↔
      m = alpha * (rho - 1) / (phi - 1) := by
  rw [both_eq_zero_iff hW hphi hs ht]
  exact sub_eq_zero

end CollatzConjecture.MergingAlphaStrict
