import Collatz.Community.Ledger.QBMeasureStrict2Stage16

/- [lean-e] Q(B) stage 17 (draft, do-not-submit until stage 16
lands): M-wrapper for the strict interior comparisons of stage 16
(pieces 2, 3, 6), under the identification hypothesis M = qbM on
[1, 3/2] (explicit, NOT established here). Window enumeration and
Collatz dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem M_mem_piece2_strict_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : 256 / 243 < θ) (h2 : θ < 2432 / 2187) :
    245 / 1296 < M θ ∧ M θ < 263 / 1368 := by
  rw [hM θ (by norm_num at h1 ⊢; linarith)
    (by norm_num at h2 ⊢; linarith)]
  exact qbM_mem_piece2_strict h1 h2

theorem M_mem_piece3_strict_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : 2432 / 2187 < θ) (h2 : θ < 66560 / 59049) :
    263 / 1368 < M θ ∧ M θ < 81 / 416 := by
  rw [hM θ (by norm_num at h1 ⊢; linarith)
    (by norm_num at h2 ⊢; linarith)]
  exact qbM_mem_piece3_strict h1 h2

theorem M_mem_piece6_strict_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : 74240 / 59049 < θ) (h2 : θ < 3 / 2) :
    1 / 8 + 1328 / 19683 < M θ ∧ M θ < 1907 / 9280 := by
  rw [hM θ (by norm_num at h1 ⊢; linarith) h2.le]
  exact qbM_mem_piece6_strict h1 h2

end CollatzConjecture.QBMeasure
