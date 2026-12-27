import Collatz.Community.Ledger.OneFamilyRetainedSource
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OriginalSparseGuardedLabel

open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyRetainedSource (ForwardPaid)
open TriplingOneFamilySparseRequests (Q)

/-- For one invariant predicate, its comparisons on the original unpaid
full-horizon residual determine its value at every positive integer. -/
theorem constant_of_guarded {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ b, S b → Residual4 b → ¬ ForwardPaid b → Q P b)
    (n : ℕ) (pos : 0 < n) : P n ↔ P 1 := by
  classical
  refine OneFamilyPaperSourceRule.constant_of_S inv ?_ n pos
  intro c pc sc
  refine TriplingOneFamilySparseRequests.agreement (fuel := Nat.size)
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv ?_ pc
    (OneFamilyChainEndToEnd.S_mod_nine sc)
  intro b pb sb below
  by_cases residual : Residual4 b
  · by_cases paid : ForwardPaid b
    · obtain ⟨i, j, left_pos, left_price, right_pos, right_price⟩ := paid
      have at_b : OneFamilyChainEndToEnd.V b = b :=
        TriplingOneFamilySparseRequests.rank_at_sparse sb
      have funded (x : ℕ) (px : 0 < x) (price : 196609*x ≤ b) : P x ↔ P 1 := by
        have cash : 196609*x ≤ OneFamilyChainEndToEnd.V b := by
          rw [at_b]
          exact price
        exact TriplingOneFamilySparseRequests.interval (fuel := Nat.size)
          OneFamilyPaperSourceRule.sourceRule_paperRequests
          OneFamilyPaperRequestBounds.paper_ray_bounds inv below px cash
      have left := (OneFamilyChainEndToEnd.label_iterate inv i b).trans
        (funded _ left_pos left_price)
      have right := (OneFamilyChainEndToEnd.label_iterate inv j (9*b-1)).trans
        (funded _ right_pos right_price)
      exact left.trans right.symm
    · exact gates b sb residual paid
  · exact TriplingFullHorizonResidual.outside_r4_step P inv b pb sb residual below

#print axioms constant_of_guarded

end CollatzConjecture.OriginalSparseGuardedLabel
