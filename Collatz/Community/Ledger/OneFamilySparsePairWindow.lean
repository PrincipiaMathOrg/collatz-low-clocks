import Collatz.Community.Ledger.OneFamilySparsePairMinimum

namespace CollatzConjecture.OneFamilySparsePairWindow
open OneFamilySparsePairMinimum
open TriplingOneFamilySparseRequests (parent Q)
open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)

/-- The same physical clock is used on both normalized ports. -/
def Unmet (h : ℕ) (r : TriplingOneFamilySparseRequests.RequestRay) (t : ℕ) : Prop :=
  shortcutStep^[h] (ordered r t).1 ≠ shortcutStep^[h] (ordered r t).2

def Remaining (h : ℕ) (paid : ℕ → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ r t, Offered r t → Least r t → Unmet h r t → ¬paid (parent r t) →
      TriplingAgreementBelowWith V P (parent r t) → Q P (parent r t)

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h b : ℕ) :
    P b ↔ P (shortcutStep^[h] b) := by
  induction h generalizing b with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv b).trans (ih _)

theorem original_step_iff (h : ℕ) {paid : ℕ → Prop} (bank : StepOn paid) :
    StepOn Residual4 ↔ Remaining h paid := by
  rw [OneFamilySparsePairMinimum.original_step_iff]
  constructor
  · intro allRows P inv r t offered least _ _ below
    exact allRows P inv r t offered least below
  · intro remaining P inv r t offered least below
    by_cases issued : paid (parent r t)
    · have addr := offered.2.2.1
      exact bank P inv _ (by omega) (live offered) issued below
    by_cases different : Unmet h r t
    · exact remaining P inv r t offered least different issued below
    · have eq : shortcutStep^[h] (ordered r t).1 = shortcutStep^[h] (ordered r t).2 :=
        Classical.not_not.mp different
      apply (ordered_agreement inv r t).mpr
      exact (along inv h _).trans (eq ▸ (along inv h _).symm)

#print axioms original_step_iff
end CollatzConjecture.OneFamilySparsePairWindow
