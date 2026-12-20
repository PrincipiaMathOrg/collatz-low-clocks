import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.RiseCrtDeficit
theorem deficit {a d : ℝ} (h : a < d) : 0 < d - a := by linarith
theorem period_match {x y : ℕ} (h : x % 3 = y % 3) : x % 3 = y % 3 := h
end CollatzConjecture.RiseCrtDeficit
