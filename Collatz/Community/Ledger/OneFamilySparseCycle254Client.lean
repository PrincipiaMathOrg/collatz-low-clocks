import Collatz.Community.Ledger.OneFamilySparseCycle254

namespace CollatzConjecture.OneFamilySparseCycle254Client
open OneFamilySparseCycle254
open TriplingFullHorizonResidual (Residual4)

theorem original : OneFamilyResidual.StepOn (fun b => Residual4 b ∧ ∃ t, b=buyer t) :=
  original_step

theorem outside : OneFamilyResidual.StepOn Residual4 ↔
    OneFamilyResidual.StepOn (fun b => Residual4 b ∧ ∀ t, b≠buyer t) := residual_iff

theorem paired {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := paid inv t below

#print axioms original
#print axioms outside
#print axioms paired
#print axioms OneFamilySparseCycle254.paid_of_sources
end CollatzConjecture.OneFamilySparseCycle254Client
