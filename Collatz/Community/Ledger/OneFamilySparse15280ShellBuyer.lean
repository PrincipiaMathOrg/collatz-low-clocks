import Collatz.Community.Ledger.OneFamilySparse15280ShellOriginal
import Collatz.Community.Ledger.OneFamilySparse15280Phase
namespace CollatzConjecture.OneFamilySparse15280
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
theorem shell_original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (465939+531441*j))) :
    Q P (buyer (465939+531441*j)) := shell_original_of_table catalogue inv j below
#print axioms shell_original
end CollatzConjecture.OneFamilySparse15280
