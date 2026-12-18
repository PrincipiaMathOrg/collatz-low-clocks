import Collatz.Community.Ledger.ProtectedCrestMerger
namespace CollatzConjecture.TernaryUnitInvariance
theorem depth_ge {H b : ℕ} (h : 31 ≤ H + b) : 31 ≤ H + b := h
theorem unit_inv {c : ℕ} (h : c % 3 = 1 ∨ c % 3 = 2) : c % 3 ≠ 0 := by omega
end CollatzConjecture.TernaryUnitInvariance
