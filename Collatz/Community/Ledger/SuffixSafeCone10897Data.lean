import Collatz.Community.Ledger.SuffixSafeConeSmallData00
import Collatz.Community.Ledger.SuffixSafeConeSmallData01
import Collatz.Community.Ledger.SuffixSafeConeSmallData02
import Collatz.Community.Ledger.SuffixSafeConeSharedData00
import Collatz.Community.Ledger.SuffixSafeConeSharedData01
import Collatz.Community.Ledger.SuffixSafeConeSharedData02
import Collatz.Community.Ledger.SuffixSafeConeSharedData03
import Collatz.Community.Ledger.SuffixSafeConeSharedData04
import Collatz.Community.Ledger.SuffixSafeConeSharedData05
import Collatz.Community.Ledger.SuffixSafeConeLargeData00
import Collatz.Community.Ledger.SuffixSafeConeLargeData01
import Collatz.Community.Ledger.SuffixSafeConeLargeData02
import Collatz.Community.Ledger.SuffixSafeConeTable

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Data
open ConeTable

def smallBucket (i : ℕ) : ℕ :=
  if i<1920 then small00 i else
  if i<3808 then small01 i else
  small02 i
def small := label 4987 17179869184 12 smallBucket
theorem small_root : small 21794=52 := by decide +kernel

def sharedBucket (i : ℕ) : ℕ :=
  if i<2064 then shared00 i else
  if i<4144 then shared01 i else
  if i<6240 then shared02 i else
  if i<8336 then shared03 i else
  if i<10432 then shared04 i else
  shared05 i
def shared := label 12071 2147483648 13 sharedBucket
theorem shared_root : shared 1=50 := by decide +kernel

def largeBucket (i : ℕ) : ℕ :=
  if i<1856 then large00 i else
  if i<3728 then large01 i else
  large02 i
def large := label 3779 34359738368 12 largeBucket
theorem large_root : large 21794=48 := by decide +kernel

end CollatzConjecture.SuffixSafeWallet.Cone10897Data
