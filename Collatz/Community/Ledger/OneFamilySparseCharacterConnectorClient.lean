import Collatz.Community.Ledger.OneFamilySparseCharacterConnector

namespace CollatzConjecture.OneFamilySparseCharacterConnectorClient
open OneFamilySparseCharacterConnector

theorem original : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun c => TriplingFullHorizonResidual.Residual4 c ∧ ∀ t, c ≠ buyer t) := residual_iff

#print axioms original
#check self_wallet
#check tariffs
#check contacts
end CollatzConjecture.OneFamilySparseCharacterConnectorClient
