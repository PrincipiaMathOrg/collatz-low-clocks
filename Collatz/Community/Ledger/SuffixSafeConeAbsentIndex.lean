import Collatz.Community.Ledger.SuffixSafeConeAbsentData0
import Collatz.Community.Ledger.SuffixSafeConeAbsentData1
import Collatz.Community.Ledger.SuffixSafeConeAbsentData2
import Collatz.Community.Ledger.SuffixSafeConeAbsentData3
import Collatz.Community.Ledger.SuffixSafeConeTable
namespace CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
def bucket (i : ℕ) : ℕ :=
  if i < 2048 then piece0Bucket (i-0) else
  if i < 4096 then piece1Bucket (i-2048) else
  if i < 6144 then piece2Bucket (i-4096) else
  piece3Bucket (i-6144)
def membership := ConeTable.label 8191 262144 14 bucket
def eligible (B : ℕ) := decide (membership (B/144)=0)
theorem minimum : membership 0=1 := by decide +kernel
end CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
