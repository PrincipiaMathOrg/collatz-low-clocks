import Collatz.Community.Ledger.OneFamilySparseJacobi6781Issuer
import Collatz.Community.Ledger.OneFamilySparseJacobi6781Guard
import Collatz.Community.Ledger.OneFamilySparseJacobi6781Payment

namespace CollatzConjecture.OneFamilySparseJacobi6781Client
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (Q)

/-- At this genuine original Sparse buyer, the charge selects a same-clock
physical merger of the two ports for every shortcut-invariant label. -/
theorem live_payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    S 29295946 ∧ Residual4 29295946 ∧ Accepts 29295946 2032970 (2^21) ∧ Q P 29295946 := by
  have hit : Accepts 29295946 2032970 (2^21) := by
    apply (actual_membership 29295946 2032970 21 0).mpr
    exact ⟨13,rfl⟩
  exact ⟨OneFamilySparseJacobi6781Issuer.retained,
    OneFamilySparseJacobi6781Guard.fourth,hit,OneFamilySparseJacobi6781Payment.paid inv _ hit⟩

#print axioms live_payment

end CollatzConjecture.OneFamilySparseJacobi6781Client
