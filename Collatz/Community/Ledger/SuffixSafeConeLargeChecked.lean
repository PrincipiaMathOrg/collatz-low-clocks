import Collatz.Community.Ledger.SuffixSafeConeLargeBuckets00000
import Collatz.Community.Ledger.SuffixSafeConeLargeBuckets00768
import Collatz.Community.Ledger.SuffixSafeConeLargeBuckets01536
import Collatz.Community.Ledger.SuffixSafeConeLargeBuckets02304
import Collatz.Community.Ledger.SuffixSafeConeLargeBuckets03072

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

theorem largeChecked (i : ℕ) (h : i < 3779) : largeOK i=true := by
  by_cases bound1536 : i < 1536
  · by_cases bound768 : i < 768
    · exact largeRange0 i (by omega) (by omega)
    · exact largeRange768 i (by omega) (by omega)
  · by_cases bound2304 : i < 2304
    · exact largeRange1536 i (by omega) (by omega)
    · by_cases bound3072 : i < 3072
      · exact largeRange2304 i (by omega) (by omega)
      · exact largeRange3072 i (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
