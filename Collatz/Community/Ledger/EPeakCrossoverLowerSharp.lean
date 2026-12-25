import Mathlib

/-!
Abstract packaging for E_peak crossover lower bound. Concrete
identification and finite/analytic case checks are explicit caller
hypotheses, not established.
-/

namespace EPeakCrossoverLowerSharp

/-- Lower bound `delta_c ≥ -1/20480` from case hypotheses:
analytic `s ≥ 24`, analytic `delta ≥ 6`, finite exact box. -/
theorem lower_bound {deltaC : ℝ} {s delta : ℕ}
    (hcase : 24 ≤ s ∨ 6 ≤ delta ∨ (16 ≤ s ∧ s ≤ 23 ∧ 2 ≤ delta ∧ delta ≤ 5))
    (h24 : 24 ≤ s → -3315 / 100000000 < deltaC)
    (h6 : 6 ≤ delta → -4709 / 100000000 < deltaC)
    (hfin : 16 ≤ s ∧ s ≤ 23 ∧ 2 ≤ delta ∧ delta ≤ 5 →
      -1 / 20480 ≤ deltaC) :
    -1 / 20480 ≤ deltaC := by
  rcases hcase with h | h | h
  · have := h24 h; norm_num at this ⊢; linarith
  · have := h6 h; norm_num at this ⊢; linarith
  · exact hfin h

/-- Factorisation bound packaging: `-B ≤ 7r/25 + 14K/25 + 36e/5`
with the j≥8 offset `main*36e/5 ≤ h/D` gives the combined bound. -/
theorem factor_bound {B r K e main h D : ℝ}
    (hB : -B ≤ 7 * r / 25 + 14 * K / 25 + 36 * e / 5)
    (hoff : main * (36 * e / 5) ≤ h / D) :
    -B ≤ 7 * r / 25 + 14 * K / 25 + 36 * e / 5 ∧
    main * (36 * e / 5) ≤ h / D :=
  ⟨hB, hoff⟩

/-- Sharp two-sided q* interval algebra from delta_c bounds. -/
theorem qstar_interval {qStar deltaC Uc : ℝ}
    (hq : qStar = 4 + 8 / 3 * deltaC)
    (hlo : -1 / 20480 ≤ deltaC)
    (hhi : deltaC ≤ 1 / (4 * Uc)) :
    4 - 1 / 7680 ≤ qStar ∧ qStar ≤ 4 + 2 / (3 * Uc) := by
  have h2 : 8 / 3 * deltaC ≤ 2 / (3 * Uc) := by
    by_cases hU : Uc = 0
    · simp [hU] at hhi ⊢; linarith
    · have hmul := mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 8 / 3)
      have heq : 8 / 3 * (1 / (4 * Uc)) = 2 / (3 * Uc) := by field_simp; ring
      rw [heq] at hmul; exact hmul
  constructor <;> rw [hq] <;> linarith [hlo, h2]

end EPeakCrossoverLowerSharp
