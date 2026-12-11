import Collatz.Community.Ledger.SuffixSafeConePhysicalRows000
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows006
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows030
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows054
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
import Collatz.Community.Ledger.SuffixSafeConePhysicalRows294

namespace CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
open ConePhysicalScreen
theorem original {B : ℕ} (h : TriplingMersenneSupport.S B) : eligible B=true := by
  apply original_of_chunks _ h
  intro i limit
  by_cases h0 : i < 6
  · exact range000 i (by omega) h0
  by_cases h6 : i < 30
  · exact range006 i (by omega) h6
  by_cases h30 : i < 54
  · exact range030 i (by omega) h30
  by_cases h54 : i < 78
  · exact range054 i (by omega) h54
  by_cases h78 : i < 102
  · exact range078 i (by omega) h78
  by_cases h102 : i < 126
  · exact range102 i (by omega) h102
  by_cases h126 : i < 150
  · exact range126 i (by omega) h126
  by_cases h150 : i < 174
  · exact range150 i (by omega) h150
  by_cases h174 : i < 198
  · exact range174 i (by omega) h174
  by_cases h198 : i < 222
  · exact range198 i (by omega) h198
  by_cases h222 : i < 246
  · exact range222 i (by omega) h222
  by_cases h246 : i < 270
  · exact range246 i (by omega) h246
  by_cases h270 : i < 294
  · exact range270 i (by omega) h270
  exact range294 i (by omega) limit
end CollatzConjecture.SuffixSafeWallet.ConePhysicalRows
