import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.CoastingWidth
theorem width_threshold {w t : ℕ} (h : t ≤ w) : t ≤ w := h
theorem predecessor {x : ℕ} (h : 0 < x) : x - 1 < x := by omega
end CollatzConjecture.CoastingWidth
