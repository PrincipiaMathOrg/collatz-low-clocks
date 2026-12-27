import Collatz.Community.Ledger.OneFamilySparse15061Ballot
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse15061BallotJacobi
open HeightOneSparseJacobiOriginal TriplingMersenneSupport TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd OneFamilySparse15063Parent OneFamilySparseDeadCylinder
open OneFamilySparse15061Ballot

/-- A genuine Jacobi reading selects an original-price comparison on the
whole cofactor cylinder whenever its affine issuer has a certified drop. -/
theorem selected {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (k r h : ℕ) (within : h ≤ Nat.size (issuer r))
    (pass : contracts (issuer r) (995328*2^k) h (issuer r) (995328*2^k) = true)
    (hit : Accepts b (buyer (11+8*r)) (2^(27+k)*3^2))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨u,eqn⟩ := (actual_membership _ _ (27+k) 2).mp hit
  have rep : b = buyer (11+8*(r+2^k*u)) := by
    rw [eqn]
    unfold buyer
    rw [pow_add]
    ring
  rw [rep] at below ⊢
  exact paid_of_contract r (2^k) h within pass u inv below

#print axioms selected
end CollatzConjecture.OneFamilySparse15061BallotJacobi
