import Collatz.Community.Ledger.OneFamilySparsePureBinary

namespace CollatzConjecture.OneFamilySparsePureBinaryClient
open OneFamilySparsePureBinary

theorem two_classes : OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ selected b) :=
  original_step

theorem one_donor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer66 t)) :
    P (buyer66 t) ↔ P (9*buyer66 t-1) := single_paid inv t below

theorem remaining : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧ ¬selected b) :=
  residual_iff

#print axioms two_classes
#print axioms one_donor
#print axioms remaining
#print axioms OneFamilySparsePureBinary.anchor_paid_of_sources
end CollatzConjecture.OneFamilySparsePureBinaryClient
