import Collatz.Community.Ledger.QBMeasurePieceMonoStage12

/- [lean-e] Q(B) stage 13 (draft, do-not-submit until stage 12
lands): complete endpoint/join value table of the explicit
6-piece qbM with the strict order of consecutive join values
(exact-verified), and the M-wrapper inheriting the table under
the identification hypothesis (explicit, NOT established here).
Window enumeration and Collatz dynamics are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_join_values_order :
    qbM (256 / 243) < qbM (2432 / 2187) ∧
    qbM (2432 / 2187) < qbM (66560 / 59049) ∧
    qbM (66560 / 59049) < qbM (32 / 27) ∧
    qbM (74240 / 59049) < qbM (32 / 27) ∧
    qbM (256 / 243) < qbM 1 ∧
    qbM (3 / 2) < qbM (74240 / 59049) := by
  rw [qbM_at_min_join, qbM_at_join2, qbM_at_join3, qbM_at_max_join,
    qbM_at_join5, qbM_one, qbM_three_half]
  norm_num

theorem M_join_values_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    M 1 = 1 / 8 + 1328 / 19683 ∧
    M (256 / 243) = 245 / 1296 ∧
    M (2432 / 2187) = 263 / 1368 ∧
    M (66560 / 59049) = 81 / 416 ∧
    M (32 / 27) = 7229 / 34992 ∧
    M (74240 / 59049) = 1907 / 9280 ∧
    M (3 / 2) = 1 / 8 + 1328 / 19683 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hM _ (by norm_num) (by norm_num)]
  · exact qbM_one
  · exact qbM_at_min_join
  · exact qbM_at_join2
  · exact qbM_at_join3
  · exact qbM_at_max_join
  · exact qbM_at_join5
  · exact qbM_three_half

end CollatzConjecture.QBMeasure
