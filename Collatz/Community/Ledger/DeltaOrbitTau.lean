import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.DeltaOrbitTau
theorem tau_pos {tau b : ℝ} (h : tau > 0.416 * b) (hb : 0 < b) : 0 < tau := by linarith
theorem digit_dead {d : ℕ} (h : d % 3 = 2) : d % 3 ≠ 0 := by omega
theorem j_bound {j tau R : ℝ} (h : j ≤ tau + 3.103 * R + 3.71) : j ≤ tau + 3.103 * R + 3.71 := h
end CollatzConjecture.DeltaOrbitTau
