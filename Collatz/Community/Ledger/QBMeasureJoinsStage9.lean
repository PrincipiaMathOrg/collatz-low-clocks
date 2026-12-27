import Collatz.Community.Ledger.QBMeasureFormulaStage8

/- [lean-e] Q(B) stage 9 (draft, do-not-submit until stage 8 lands):
remaining join values of the explicit 6-piece qbM (exact-verified:
263/1368 at 2432/2187, 81/416 at 66560/59049, 1907/9280 at
74240/59049, both adjacent pieces agreeing), and the consumer
wrapper: any M identified with qbM on [1, 3/2] (identification as
explicit hypothesis, NOT established here) inherits the bounds
245/1296 <= M theta <= 7229/34992 with both extremes attained.
Window enumeration / M = qbM identification and Collatz dynamics
are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_at_join2 : qbM (2432 / 2187) = 263 / 1368 := by
  unfold qbM; norm_num

theorem qbM_at_join3 : qbM (66560 / 59049) = 81 / 416 := by
  unfold qbM; norm_num

theorem qbM_at_join5 : qbM (74240 / 59049) = 1907 / 9280 := by
  unfold qbM; norm_num

theorem M_mem_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {θ : ℝ} (h1 : (1 : ℝ) ≤ θ) (h2 : θ ≤ 3 / 2) :
    245 / 1296 ≤ M θ ∧ M θ ≤ 7229 / 34992 := by
  rw [hM θ h1 h2]
  exact qbM_mem h1 h2

theorem M_extremes_attained_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ) :
    M (256 / 243) = 245 / 1296 ∧ M (32 / 27) = 7229 / 34992 := by
  constructor
  · rw [hM _ (by norm_num) (by norm_num)]
    exact qbM_at_min_join
  · rw [hM _ (by norm_num) (by norm_num)]
    exact qbM_at_max_join

end CollatzConjecture.QBMeasure
