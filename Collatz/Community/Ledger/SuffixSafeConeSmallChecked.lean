import Collatz.Community.Ledger.SuffixSafeConeSmallBuckets00000
import Collatz.Community.Ledger.SuffixSafeConeSmallBuckets00768
import Collatz.Community.Ledger.SuffixSafeConeSmallBuckets01536
import Collatz.Community.Ledger.SuffixSafeConeSmallBuckets02304
import Collatz.Community.Ledger.SuffixSafeConeSmallBuckets03072
import Collatz.Community.Ledger.SuffixSafeConeSmallBuckets03840
import Collatz.Community.Ledger.SuffixSafeConeSmallBuckets04608

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

theorem smallChecked (i : ℕ) (h : i < 4987) : smallOK i=true := by
  by_cases bound2304 : i < 2304
  · by_cases bound768 : i < 768
    · exact smallRange0 i (by omega) (by omega)
    · by_cases bound1536 : i < 1536
      · exact smallRange768 i (by omega) (by omega)
      · exact smallRange1536 i (by omega) (by omega)
  · by_cases bound3840 : i < 3840
    · by_cases bound3072 : i < 3072
      · exact smallRange2304 i (by omega) (by omega)
      · exact smallRange3072 i (by omega) (by omega)
    · by_cases bound4608 : i < 4608
      · exact smallRange3840 i (by omega) (by omega)
      · exact smallRange4608 i (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
