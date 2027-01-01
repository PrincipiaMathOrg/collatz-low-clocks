import Mathlib
import Collatz.Community.Ledger.SplitMu505

/-! SplitMu505 improvement over SplitMu500 rung (lean-g PREP,
do-not-submit until SplitMu505 lands). Abstract-conditional
only: Gamma NOT established in Lean for the actual system.
Consumer StepOnS/Q(B) rung comparison. -/

namespace SplitMu505Improvement

theorem improvement_facts :
    (1000000 / 651617 : ℚ) < 10000 / 6513
      ∧ (10000 / 6513 : ℚ) - 1000000 / 651617
        = 3170000 / 4243981521
      ∧ (6513 / 33026 : ℚ) < 651617 / 3303234
      ∧ (651617 / 3303234 : ℚ) - 6513 / 33026
        = 1585000 / 27273151521
      ∧ (11 / 50 : ℚ) - 1099 / 5000 = 1 / 5000 := by
  norm_num

#print axioms improvement_facts

end SplitMu505Improvement
