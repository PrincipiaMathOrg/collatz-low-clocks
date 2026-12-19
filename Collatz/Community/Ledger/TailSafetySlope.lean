import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.TailSafetySlope
theorem tail_bound {R x : ℝ} {d : ℕ} (h : x ≤ R * (2/3)^d) : x ≤ R * (2/3)^d := h
theorem slope_lt_one : (2:ℝ)/3 < 1 := by norm_num
end CollatzConjecture.TailSafetySlope
