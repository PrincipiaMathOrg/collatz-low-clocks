import Collatz.Community.Ledger.QBMeasureStrictStage14

/- [lean-e] Q(B) stage 15 (draft, do-not-submit until stage 14
lands): M-wrapper for the strict interior comparisons of stage 14,
under the identification hypothesis M = qbM on [1, 3/2] (explicit,
NOT established here). Window enumeration and Collatz dynamics are
NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem M_lt_M_one_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) < θ) (h2 : θ ≤ 256 / 243) :
    M θ < M 1 := by
  rw [hM θ h1.le (by norm_num at h2 ⊢; linarith),
    hM 1 le_rfl (by norm_num)]
  exact qbM_lt_qbM_one_of_mem_piece1 h1 h2

theorem M_gt_min_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ < 256 / 243) :
    245 / 1296 < M θ := by
  rw [hM θ h1 (by norm_num at h2 ⊢; linarith)]
  exact qbM_gt_min_of_mem_piece1 h1 h2

theorem M_lt_max_of_eq_qbM_piece4 {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : 66560 / 59049 < θ) (h2 : θ < 32 / 27) :
    M θ < 7229 / 34992 := by
  rw [hM θ (by norm_num at h1 ⊢; linarith)
    (by norm_num at h2 ⊢; linarith)]
  exact qbM_lt_max_of_mem_piece4 h1 h2

theorem M_lt_max_of_eq_qbM_piece5 {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : 32 / 27 < θ) (h2 : θ ≤ 74240 / 59049) :
    M θ < 7229 / 34992 := by
  rw [hM θ (by norm_num at h1 ⊢; linarith)
    (by norm_num at h2 ⊢; linarith)]
  exact qbM_lt_max_of_mem_piece5 h1 h2

end CollatzConjecture.QBMeasure
