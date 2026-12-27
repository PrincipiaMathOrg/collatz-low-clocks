import Collatz.Community.Ledger.B8142TwoPathsCore

/- stop_selective fund (lean-0f415db2d669), staged core.
   Word arithmetic, fund-false interface, and the H ≥ 5
   window. NOT established here: Queried membership of c = B,
   the fund definition, fork/self exclusion, or lower funding.
   Per the critic note, a finite menu misses cofinal callers.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.StopSelectiveFundCore

/-- The exact word [2, 2, 5]: length 3, sum 9, product 20. -/
theorem word_225 : [2, 2, 5].length = 3 ∧
    [2, 2, 5].sum = 9 ∧ [2, 2, 5].prod = 20 := by
  decide

/-- Fund false for every wallet W on the upper arm, as a
    caller hypothesis, gives no funded upper leaf. -/
theorem upper_unfunded {W : Type} {fund : W → Prop}
    (hfalse : ∀ w, ¬ fund w) : ¬ ∃ w, fund w := by
  rintro ⟨w, hw⟩
  exact hfalse w hw

/-- Lower window H ≥ 5: H - 5 is a natural offset and
    2^H ≥ 32. -/
theorem lower_window {H : ℕ} (hH : 5 ≤ H) :
    32 ≤ 2 ^ H ∧ H = 5 + (H - 5) := by
  constructor
  · calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hH
  · omega

end CollatzConjecture.StopSelectiveFundCore
