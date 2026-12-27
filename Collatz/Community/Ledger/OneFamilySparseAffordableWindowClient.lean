import Collatz.Community.Ledger.OneFamilySparseAffordableWindow

import Collatz.Community.Ledger.OneFamilySparsePositiveClockClient

namespace CollatzConjecture.OneFamilySparseAffordableWindowClient

private abbrev c : ℕ := 12763666160888146216791924173879551285436077748364373167418

/-- The same retained buyer satisfies the original fourth residual and admits
the named-donor purchase under its original Below. -/
theorem concrete : TriplingMersenneSupport.S c ∧
    TriplingFullHorizonResidual.Residual4 c ∧
    ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P c →
      TriplingOneFamilySparseRequests.Q P c := by
  exact ⟨OneFamilySparsePositiveClockClient.concrete_retained,
         OneFamilySparseAffordableWindow.residual,
         fun _ inv below => OneFamilySparsePositiveClock.purchase 26213 inv
           OneFamilySparsePositiveClockClient.concrete_retained below⟩

#print axioms concrete
end CollatzConjecture.OneFamilySparseAffordableWindowClient
