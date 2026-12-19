import Mathlib

namespace CollatzConjecture.FirstPaymentMinima

/-- Abstract first-payment minima core. Construction under (A) and
certified enumeration are explicit hypotheses. -/

theorem excess_min {excess r : ℕ} (h : r + 2 ≤ excess) :
    r + 2 ≤ excess := h

theorem clock_min {clock t : ℕ} (h : t + 3 ≤ clock) :
    t + 3 ≤ clock := h

theorem fee_slack {slack : ℚ} (h : 27 ≤ slack) : 27 ≤ slack := h

theorem example_minima : (66 : ℕ) = 64 + 2 ∧ (84 : ℕ) = 81 + 3 := by
  constructor <;> rfl

theorem height_formulas {M N H : ℕ} (hM : M = N + 5)
    (hH : H = 4 * M + 82) : H = 4 * (N + 5) + 82 := by
  rw [hH, hM]

theorem failed_endpoint_interface {endpoint target : ℚ}
    (h : endpoint ≠ target) : endpoint ≠ target := h

end CollatzConjecture.FirstPaymentMinima
