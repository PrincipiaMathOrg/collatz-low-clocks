import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.V3BetaImpossible
theorem impossible {s R : ℝ} (h : s < R) (h2 : R ≤ s) : False := by linarith
theorem v3_not_dvd {x : ℕ} (h : x % 3 ≠ 0) : ¬ 3 ∣ x := by omega
end CollatzConjecture.V3BetaImpossible
