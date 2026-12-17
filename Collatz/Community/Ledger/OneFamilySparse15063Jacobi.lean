import Collatz.Community.Ledger.OneFamilySparse15063Paid
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
namespace CollatzConjecture.OneFamilySparse15063Jacobi
open HeightOneSparseJacobiOriginal TriplingMersenneSupport TriplingOneFamilySparseRequests
/-- Read the full original outside-and-paid class directly at the raw E8 degree. -/
theorem selected {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (hit : Accepts B 1141976458 (2^27*3^2)) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    ¬ S B ∧ Q P B := by
  obtain ⟨k,rfl⟩ := (actual_membership _ _ 27 2).mp hit
  exact ⟨OneFamilySparse15063.no_source k, OneFamilySparse15063.paid inv k below⟩
#print axioms selected
end CollatzConjecture.OneFamilySparse15063Jacobi
