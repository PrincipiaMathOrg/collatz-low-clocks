import Collatz.Community.Ledger.HeightOneDenseOriginalBuyers
import Collatz.Community.Ledger.HeightOneBinaryDepthBudget

namespace CollatzConjecture.HeightOneDenseOriginalDepth

open HeightOneBinaryDepthBudget (m gate_budget depth_budget)
open HeightOneDensePhysicalBallot (DepthBudget)
open HeightOneDenseOriginalBuyers (Paid)
open HeightOneDyadicRefinements (DenseBuy)

theorem integer_budget : DepthBudget := by
  intro d
  refine ⟨m d, ?_, ?_, gate_budget d, ?_⟩
  · unfold m; omega
  · unfold m; omega
  calc
    2*(2^d*5^(5*m d)) ≤ (2^1377*37778931862957157515264)*(2^d*5^(5*m d)) :=
      Nat.mul_le_mul_right _ (by decide +kernel)
    _ = ((2^1377*37778931862957157515264)*2^d)*5^(5*m d) := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := depth_budget d

/-- Every binary progression of positive buyers has a subprogression settled
for both original price rules and every shortcut-invariant predicate. -/
theorem dense_original : DenseBuy Paid := HeightOneDenseOriginalBuyers.dense integer_budget

/-- Sufficient propagation property, with the arithmetic premise discharged. -/
theorem original_pair
    (persist : ∀ z, ¬ Paid z → ∃ a d : ℕ, ∀ k : ℕ, ¬ Paid (a+2^d*k)) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  HeightOneDenseOriginalBuyers.both_of_failure_progression integer_budget persist

#print axioms integer_budget
#print axioms dense_original
#print axioms original_pair
end CollatzConjecture.HeightOneDenseOriginalDepth
