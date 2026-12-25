import Collatz.Community.Ledger.QBMeasureStrictTableStage18

/- [lean-e] Q(B) stage 19 (draft, do-not-submit until stage 18
lands): M-wrapper for the combined strict-interior table of stage
18, under the identification hypothesis M = qbM on [1, 3/2]
(explicit, NOT established here). Window enumeration and Collatz
dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem M_strict_interior_table_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    (∀ θ : ℝ, 1 < θ → θ ≤ 256 / 243 → M θ < M 1) ∧
    (∀ θ : ℝ, 1 ≤ θ → θ < 256 / 243 → 245 / 1296 < M θ) ∧
    (∀ θ : ℝ, 256 / 243 < θ → θ < 2432 / 2187 →
      245 / 1296 < M θ ∧ M θ < 263 / 1368) ∧
    (∀ θ : ℝ, 2432 / 2187 < θ → θ < 66560 / 59049 →
      263 / 1368 < M θ ∧ M θ < 81 / 416) ∧
    (∀ θ : ℝ, 66560 / 59049 < θ → θ < 32 / 27 →
      M θ < 7229 / 34992) ∧
    (∀ θ : ℝ, 32 / 27 < θ → θ ≤ 74240 / 59049 →
      M θ < 7229 / 34992) ∧
    (∀ θ : ℝ, 74240 / 59049 < θ → θ < 3 / 2 →
      1 / 8 + 1328 / 19683 < M θ ∧ M θ < 1907 / 9280) :=
  ⟨fun _ h1 h2 => M_lt_M_one_of_eq_qbM hM h1 h2,
    fun _ h1 h2 => M_gt_min_of_eq_qbM hM h1 h2,
    fun _ h1 h2 => M_mem_piece2_strict_of_eq_qbM hM h1 h2,
    fun _ h1 h2 => M_mem_piece3_strict_of_eq_qbM hM h1 h2,
    fun _ h1 h2 => M_lt_max_of_eq_qbM_piece4 hM h1 h2,
    fun _ h1 h2 => M_lt_max_of_eq_qbM_piece5 hM h1 h2,
    fun _ h1 h2 => M_mem_piece6_strict_of_eq_qbM hM h1 h2⟩

end CollatzConjecture.QBMeasure
