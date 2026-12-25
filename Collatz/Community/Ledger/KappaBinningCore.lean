import Mathlib
/-! # Kappa binning frontier bound: generic core
Pool-exhaustion claim of critic-parked lean-d8a956b85555.
Critic steer: average/model statement, Q at no single caller.
Only generic binning/pigeonhole interfaces. No kappa/frontier
identification, neither open step established. -/
namespace CollatzConjecture.KappaBinningCore

/-- Bin weights bounded by W/K each give total at most W when
there are K bins (K positive). -/
theorem binning_bound {K : ℕ} {W : ℝ} {w : ℕ → ℝ}
    (hK : 0 < K) (hw : ∀ i ∈ Finset.range K, w i ≤ W / K) :
    ∑ i ∈ Finset.range K, w i ≤ W := by
  calc ∑ i ∈ Finset.range K, w i
      ≤ ∑ _i ∈ Finset.range K, W / K :=
        Finset.sum_le_sum hw
    _ = W := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Some bin is at most the average W/K if total is at most W
(pigeonhole, contrapositive form). -/
theorem exists_bin_le {K : ℕ} {W : ℝ} {w : ℕ → ℝ}
    (hK : 0 < K) (htot : ∑ i ∈ Finset.range K, w i ≤ W) :
    ∃ i ∈ Finset.range K, w i ≤ W / K := by
  by_contra h
  push_neg at h
  have hsum : ∑ _i ∈ Finset.range K, W / K
      < ∑ i ∈ Finset.range K, w i :=
    Finset.sum_lt_sum (fun i hi => le_of_lt (h i hi))
      ⟨0, Finset.mem_range.mpr hK, h 0 (Finset.mem_range.mpr hK)⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp at hsum
  linarith

/-- Average does not bound every bin above. -/
theorem average_not_every_bin :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.KappaBinningCore
