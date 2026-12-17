import Collatz.Community.Ledger.OneFamilySparseMinusOne
namespace CollatzConjecture.OneFamilySparseMinusOneClient
open OneFamilySparseMinusOne OneFamilyChainEndToEnd OneFamilyResidual TriplingFullHorizonResidual
theorem all_buyers {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (b41 : TriplingAgreementBelowWith V P (buyer c41 t))
    (b44 : TriplingAgreementBelowWith V P (buyer c44 t)) :
    ((P (buyer c41 t) ↔ P 1) ∧ (P (9*buyer c41 t-1) ↔ P 1)) ∧
    ((P (buyer c44 t) ↔ P 1) ∧ (P (9*buyer c44 t-1) ↔ P 1)) :=
  ⟨paid (Or.inl rfl) inv t b41, paid (Or.inr rfl) inv t b44⟩
theorem clause : StepOn (fun b => Residual4 b ∧ selected b) := original_step
theorem remaining : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬selected b) :=
  outside_iff
#print axioms OneFamilySparseMinusOne.clocks
#print axioms OneFamilySparseMinusOne.paid_of_sources
#print axioms all_buyers
#print axioms clause
#print axioms remaining
end CollatzConjecture.OneFamilySparseMinusOneClient
