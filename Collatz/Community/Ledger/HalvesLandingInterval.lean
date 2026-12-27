import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.HalvesLandingInterval
theorem interval_bound {x M : ℝ} (h : x ≤ M) : x ≤ M := h
theorem halves {x : ℝ} : x/2 + x/2 = x := by ring
end CollatzConjecture.HalvesLandingInterval
