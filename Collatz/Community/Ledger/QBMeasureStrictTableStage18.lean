import Collatz.Community.Ledger.QBMeasureStrict2MStage17

/- [lean-e] Q(B) stage 18 (draft, do-not-submit until stage 17
lands): combined strict-interior table for the explicit 6-piece
qbM, assembling stages 14 and 16 (all six pieces). The M = qbM
identification is NOT established here and remains an explicit
hypothesis for the consumer. Window enumeration and Collatz
dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_strict_interior_table :
    (∀ θ : ℝ, 1 < θ → θ ≤ 256 / 243 → qbM θ < qbM 1) ∧
    (∀ θ : ℝ, 1 ≤ θ → θ < 256 / 243 → 245 / 1296 < qbM θ) ∧
    (∀ θ : ℝ, 256 / 243 < θ → θ < 2432 / 2187 →
      245 / 1296 < qbM θ ∧ qbM θ < 263 / 1368) ∧
    (∀ θ : ℝ, 2432 / 2187 < θ → θ < 66560 / 59049 →
      263 / 1368 < qbM θ ∧ qbM θ < 81 / 416) ∧
    (∀ θ : ℝ, 66560 / 59049 < θ → θ < 32 / 27 →
      qbM θ < 7229 / 34992) ∧
    (∀ θ : ℝ, 32 / 27 < θ → θ ≤ 74240 / 59049 →
      qbM θ < 7229 / 34992) ∧
    (∀ θ : ℝ, 74240 / 59049 < θ → θ < 3 / 2 →
      1 / 8 + 1328 / 19683 < qbM θ ∧ qbM θ < 1907 / 9280) :=
  ⟨fun _ h1 h2 => qbM_lt_qbM_one_of_mem_piece1 h1 h2,
    fun _ h1 h2 => qbM_gt_min_of_mem_piece1 h1 h2,
    fun _ h1 h2 => qbM_mem_piece2_strict h1 h2,
    fun _ h1 h2 => qbM_mem_piece3_strict h1 h2,
    fun _ h1 h2 => qbM_lt_max_of_mem_piece4 h1 h2,
    fun _ h1 h2 => qbM_lt_max_of_mem_piece5 h1 h2,
    fun _ h1 h2 => qbM_mem_piece6_strict h1 h2⟩

end CollatzConjecture.QBMeasure
