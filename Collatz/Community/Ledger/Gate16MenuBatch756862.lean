import Mathlib

namespace CollatzConjecture.Gate16MenuBatch756862

/-- Exact count core for the Gate16 75.6862% menu batch part.
Source note n-9b79dfee53 (exact depth-25 computation, explicitly
not Lean-checked there) states total mass count 2545257, residual
618848 after adding r3 ranks 1001-5000, gain 377720 over a baseline
residual 996568. The receipt manifest, fd68 Ticket/cheap graph,
depth-25 connectivity and Shield identification are not supplied in
the part/thread, so they are explicit inputs. Only the exact count
arithmetic is proved here; the win count 1926409 is derived by
subtraction, not assumed. -/
theorem win_derived : 2545257 - 618848 = 1926409 := by norm_num

theorem counts_sum : 1926409 + 618848 = 2545257 := by norm_num

/-- Gain accounting: baseline residual minus gain is the new residual. -/
theorem residual_after_gain : 996568 - 377720 = 618848 := by norm_num

/-- The win share is strictly between 75.6862% and 75.6863%. -/
theorem win_share_bounds :
    (756862 : ℚ) / 1000000 < 1926409 / 2545257 ∧
    (1926409 : ℚ) / 2545257 < 756863 / 1000000 := by
  constructor <;> norm_num

/-- The residual share is strictly between 24.3137% and 24.3138%. -/
theorem residual_share_bounds :
    (243137 : ℚ) / 1000000 < 618848 / 2545257 ∧
    (618848 : ℚ) / 2545257 < 243138 / 1000000 := by
  constructor <;> norm_num

/-- Conditional split accounting at the exact stated total. -/
theorem win_exact_of_split {win : ℕ}
    (h : win + 618848 = 2545257) : win = 1926409 := by
  omega

theorem shares_sum_one :
    (1926409 : ℚ) / 2545257 + 618848 / 2545257 = 1 := by
  norm_num

end CollatzConjecture.Gate16MenuBatch756862
