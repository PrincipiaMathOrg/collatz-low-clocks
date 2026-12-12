import Collatz.Community.Ledger.SuffixSafeConeAbsentIndex
import Collatz.Community.Ledger.SuffixSafeConeMaskPrices

namespace CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices

def reject (k _ : ℕ) := !ConeMaskPrices.eligible (10+144*k)
def checked (i : ℕ) := ConeTable.check 262144 8191 i reject 14 (bucket i)
def window (lo count : ℕ) := (List.range count).all fun j => checked (lo+j)

theorem in_window {lo count i : ℕ} (ck : window lo count=true)
    (low : lo ≤ i) (high : i < lo+count) : checked i=true := by
  have h:=List.all_eq_true.mp ck (i-lo) (List.mem_range.mpr (by omega))
  have eq : lo+(i-lo)=i := by omega
  simpa only [eq] using h

theorem supported {B : ℕ} (rows : ConeFastPrices.eligible B=true) (phase : B%144=10)
    (valid : ∀ i<8191, checked i=true) : eligible B=true := by
  apply decide_eq_true
  by_contra nz
  have positive : 0 < membership (B/144) := Nat.pos_of_ne_zero nz
  have h:=ConeTable.all_entries (N:=8191) (radix:=262144) (bucket:=bucket) (depth:=14)
    (test:=reject) (by decide) valid (B/144) positive
  have eq : 10+144*(B/144)=B := by omega
  change (!ConeMaskPrices.eligible (10+144*(B/144)))=true at h
  rw [eq,ConeMaskPrices.eq,rows] at h
  exact Bool.noConfusion h

end CollatzConjecture.SuffixSafeWallet.ConeAbsentPrices
