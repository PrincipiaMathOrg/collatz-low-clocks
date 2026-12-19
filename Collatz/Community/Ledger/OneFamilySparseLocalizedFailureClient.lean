import Collatz.Community.Ledger.OneFamilySparseLocalizedFailure

namespace CollatzConjecture.OneFamilySparseLocalizedFailureClient

open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)

/-- At a finite cutoff the same buyer avoids the separately purchased family
and its two actual ordinary convergence labels differ. -/
theorem original_arms_separate {A : ℕ → Prop} (paid : StepOn A) {Z n : ℕ}
    (pos : 0 < n) (cap : n ≤ Z) (missing : ¬ ReachesOne n) :
    ∃ c, 0 < c ∧ S c ∧ Residual4 c ∧ V c < 196609*Z ∧
      TriplingAgreementBelowWith V ReachesOne c ∧ ¬A c ∧
      ¬(ReachesOne c ↔ ReachesOne (9*c-1)) := by
  obtain ⟨c,pc,sc,r4,lt,below,bad,avoids⟩ :=
    OneFamilySparseLocalizedFailure.localized_of_missing_through ⟨n,pos,cap,missing⟩
  exact ⟨c,pc,sc,r4,lt,below,avoids A paid,bad⟩

#print axioms original_arms_separate
end CollatzConjecture.OneFamilySparseLocalizedFailureClient
