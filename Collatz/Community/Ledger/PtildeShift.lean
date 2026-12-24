import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.PtildeShift
theorem shift {f : ℕ → ℕ → ℕ} {o t u : ℕ} (h : f (o + 8192) t = f o (t + u)) :
    f (o + 8192) t = f o (t + u) := h
theorem um_zero {c : ℕ} : ((1 + 32768 * c)^0 - 1) / 32768 = 0 := by norm_num
end CollatzConjecture.PtildeShift
