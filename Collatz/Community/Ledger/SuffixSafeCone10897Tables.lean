import Collatz.Community.Ledger.SuffixSafeConeBatch
import Collatz.Community.Ledger.SuffixSafeCone10897Data
import Collatz.Community.Ledger.SuffixSafeConeAbsentIndex
import Collatz.Community.Ledger.SuffixSafeConeCertifiedEntry

namespace CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
open ConeBatch Cone10897Data ConeAbsentPrices ConeTable ConeSeparation
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

def window (f : ℕ → Bool) (lo count : ℕ) := (List.range count).all fun j => f (lo+j)
theorem inWindow {f : ℕ → Bool} {lo count i : ℕ} (ck : window f lo count=true)
    (low : lo ≤ i) (high : i < lo+count) : f i=true := by
  have h:=List.all_eq_true.mp ck (i-lo) (List.mem_range.mpr (by omega))
  have eq : lo+(i-lo)=i := by omega
  simpa only [eq] using h

def smallHeavy : List (ℕ × ℕ) := [(2299,44), (2587,41), (2911,38), (3065,46), (3449,43), (3881,40), (4367,37), (4598,45), (5174,42), (5822,39), (6130,47), (6551,36), (8173,49), (10897,51), (12260,48), (16346,50), (21794,52), (309965,37), (464948,36), (619925,36), (619930,38), (1239850,37), (4184527,37), (5579369,39), (6276791,36), (8368987,36), (8369054,38), (11158649,38), (16737974,37), (133905401,36)]
def smallOK (i : ℕ) := check 17179869184 4987 i (ConeCertifiedEntry.entry eligible small shared 2142448273 smallHeavy) 12 (smallBucket i)
def smallGate := gate eligible small 2142448273
def sharedHeavy : List (ℕ × ℕ) := [(1,50), (2,49)]
def sharedOK (i : ℕ) := check 2147483648 12071 i (ConeCertifiedEntry.entry eligible shared (fun v => max (small v) (large v)) 4284896546 sharedHeavy) 13 (sharedBucket i)
def sharedGate := gate eligible shared 4284896546
def largeHeavy : List (ℕ × ℕ) := [(2299,40), (2587,37), (3065,42), (3449,39), (3881,36), (4598,41), (5174,38), (6130,43), (8173,45), (10897,47), (12260,44), (16346,46), (21794,48)]
def largeOK (i : ℕ) := check 34359738368 3779 i (ConeCertifiedEntry.entry eligible large shared 4284896546 largeHeavy) 12 (largeBucket i)
def largeGate := gate eligible large 4284896546

end CollatzConjecture.SuffixSafeWallet.Cone10897Certificates
