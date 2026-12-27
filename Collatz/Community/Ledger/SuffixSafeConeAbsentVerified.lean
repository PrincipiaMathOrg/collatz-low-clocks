import Collatz.Community.Ledger.SuffixSafeConePriceRange0000
import Collatz.Community.Ledger.SuffixSafeConePriceRange2048
import Collatz.Community.Ledger.SuffixSafeConePriceRange4096
import Collatz.Community.Ledger.SuffixSafeConePriceRange6144
import Collatz.Community.Ledger.SuffixSafeConeOriginalValidator

namespace CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem verified (i : ℕ) (high : i < 8191) : checked i=true := by
  by_cases h4096 : i < 4096
  · by_cases h2048 : i < 2048
    · exact priceRange0 i (by omega) (by omega)
    · exact priceRange2048 i (by omega) (by omega)
  · by_cases h6144 : i < 6144
    · exact priceRange4096 i (by omega) (by omega)
    · exact priceRange6144 i (by omega) (by omega)

/-- The finite excluded table omits every price supported by an original live request. -/
theorem original {B : ℕ} (sparse : TriplingMersenneSupport.S B) : eligible B=true := by
  obtain ⟨r,mem,t,st,eq,phase,no⟩:=TriplingOneFamilySparseRequests.sparse_iff.mp sparse
  exact supported (ConeFastPrices.of_original (ConePhysicalRows.original sparse)) phase verified

end CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
