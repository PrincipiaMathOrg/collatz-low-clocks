import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets00000
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets00768
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets01536
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets02304
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets03072
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets03840
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets04608
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets05376
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets06144
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets06912
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets07680
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets08448
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets09216
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets09984
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets10752
import Collatz.Community.Ledger.SuffixSafeConeSharedBuckets11520

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

theorem sharedChecked (i : ℕ) (h : i < 12071) : sharedOK i=true := by
  by_cases bound6144 : i < 6144
  · by_cases bound3072 : i < 3072
    · by_cases bound1536 : i < 1536
      · by_cases bound768 : i < 768
        · exact sharedRange0 i (by omega) (by omega)
        · exact sharedRange768 i (by omega) (by omega)
      · by_cases bound2304 : i < 2304
        · exact sharedRange1536 i (by omega) (by omega)
        · exact sharedRange2304 i (by omega) (by omega)
    · by_cases bound4608 : i < 4608
      · by_cases bound3840 : i < 3840
        · exact sharedRange3072 i (by omega) (by omega)
        · exact sharedRange3840 i (by omega) (by omega)
      · by_cases bound5376 : i < 5376
        · exact sharedRange4608 i (by omega) (by omega)
        · exact sharedRange5376 i (by omega) (by omega)
  · by_cases bound9216 : i < 9216
    · by_cases bound7680 : i < 7680
      · by_cases bound6912 : i < 6912
        · exact sharedRange6144 i (by omega) (by omega)
        · exact sharedRange6912 i (by omega) (by omega)
      · by_cases bound8448 : i < 8448
        · exact sharedRange7680 i (by omega) (by omega)
        · exact sharedRange8448 i (by omega) (by omega)
    · by_cases bound10752 : i < 10752
      · by_cases bound9984 : i < 9984
        · exact sharedRange9216 i (by omega) (by omega)
        · exact sharedRange9984 i (by omega) (by omega)
      · by_cases bound11520 : i < 11520
        · exact sharedRange10752 i (by omega) (by omega)
        · exact sharedRange11520 i (by omega) (by omega)

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
