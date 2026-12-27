import Collatz.Community.Ledger.OneFamilyWholeIssuerCatalogue
import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus

open OneFamilyIssuerPayment OneFamilyChainEndToEnd

def ray (f : Filing) : RequestRay := ⟨f.n,f.s,f.b,f.t⟩
structure FundedRow where
  sectionData : Section
  listed : hosts (ray sectionData.filing) all143=true
  positive : 0 < sectionData.filing.b

theorem charge_original (s : FundedRow) (c : Receipt) (mem : c ∈ s.sectionData.receipts)
    (k : ℕ) (pick : reads c k) {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith V P (buyer s.sectionData.filing k)) :
    Q P (buyer s.sectionData.filing k) := by
  have pos : 0 < parent (ray s.sectionData.filing) k :=
    lt_of_lt_of_le s.positive (Nat.le_add_right _ _)
  apply OneFamilyOriginalIssuerSieve.original catalogue s.listed k pos inv below
  exact fun live => OneFamilyIssuerPayment.original _ s.sectionData.paths c
    (List.all_eq_true.mp s.sectionData.verified c mem) k pick inv live below

#print axioms charge_original
end CollatzConjecture.OneFamilyOriginalIssuerSieve
