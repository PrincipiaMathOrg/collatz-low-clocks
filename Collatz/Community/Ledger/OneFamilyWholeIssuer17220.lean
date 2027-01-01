import Collatz.Community.Ledger.OneFamilyWholeIssuerCatalogue
import Collatz.Community.Ledger.OneFamilyFundedIssuer17220

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment OneFamilyChainEndToEnd OneFamilyFundedIssuer17220

theorem original17220 (k : ℕ) (pick : ∃ c ∈ receipts17220, reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith V P (95046417802+65229815808*k)) :
    Q P (95046417802+65229815808*k) := by
  apply OneFamilyOriginalIssuerSieve.original catalogue (f:=file17220) (by decide +kernel)
    k (by change 0 < 95046417802+65229815808*k; omega) inv below
  exact fun live => OneFamilyFundedIssuer17220.original17220 k pick inv live below

#print axioms original17220
end CollatzConjecture.OneFamilyOriginalIssuerSieve
