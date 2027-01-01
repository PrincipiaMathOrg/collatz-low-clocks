import Collatz.Community.Ledger.OneFamilySparseExactIssuer

namespace CollatzConjecture.OneFamilySparseExactIssuerClient
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)

/-- The finite callback can be tested on the actual source row at its matched
cofactor and on the original Residual4. Numeric cash is evaluated there. -/
theorem roots_through_from_source_rows {Z : ℕ}
    (row : ∀ r ∈ paperRequests, ∀ t, source r t ≤ Z →
      (∀ h, drops (source r t) h (source r t)=false) →
      let B := parent r t
      0 < B → S B → Residual4 B → V B = B →
      B < 196609*source r t → B ≤ 196608*source r t + 212362 →
      (ReachesOne B ↔ ReachesOne (9*B-1)))
    (n : ℕ) (pn : 0 < n) (cap : n ≤ Z) : ReachesOne n := by
  by_contra failed
  obtain ⟨m,_,within,_,_,r,mem,t,src,live,pos,sparse,residual,rank,price,sharp,diff⟩ :=
    OneFamilySparseExactIssuer.request_from_missing_through ⟨n,pn,cap,failed⟩
  exact diff (row r mem t (by simpa only [src] using within)
    (by simpa only [src] using live) pos sparse residual rank
    (by simpa only [src] using price) (by simpa only [src] using sharp))

#print axioms roots_through_from_source_rows
end CollatzConjecture.OneFamilySparseExactIssuerClient
