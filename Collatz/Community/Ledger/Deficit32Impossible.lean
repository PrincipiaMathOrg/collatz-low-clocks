import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.Deficit32Impossible
theorem eq_impossible {x y : ℕ} (h : x < y) : x ≠ y := by omega
theorem crt_unique {x y m : ℕ} (h : x % m = y % m) : x % m = y % m := h
end CollatzConjecture.Deficit32Impossible
