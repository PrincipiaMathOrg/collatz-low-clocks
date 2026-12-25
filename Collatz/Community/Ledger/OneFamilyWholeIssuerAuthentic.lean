import Collatz.Community.Ledger.OneFamilyWholeIssuerCatalogue
import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

theorem retained_iff {f : RequestRay} (listed : hosts f all143=true)
    (mem : f ∈ paperRequests) (dp : 0 < f.parentStride)
    (j : ℕ) (phase : parent f j%144=10) :
    S (parent f j) ↔ drops (source f j) (Nat.size (source f j)) (source f j)=false :=
  ⟨issued listed j,fun live => sparse_of_request mem dp phase live⟩
#print axioms retained_iff
end CollatzConjecture.OneFamilyOriginalIssuerSieve
