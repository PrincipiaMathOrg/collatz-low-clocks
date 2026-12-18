import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.EscapingPriceBand
theorem positive_share {s : ℝ} (h : 0 < s) : 0 < s := h
theorem unpaid {paid total : ℝ} (h : paid < total) : 0 < total - paid := by linarith
end CollatzConjecture.EscapingPriceBand
