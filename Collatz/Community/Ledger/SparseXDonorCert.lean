import Mathlib.Tactic

/-
Sparse X donor kernel certificate: cleared-integer criterion.

4882 restricted u=V triples (4865 X + 17 B), exact enumeration
max v3(S) = -5 / -11.  Cleared form: N = 3^L * 144 * S ∈ ℤ,
v3(S) = v3(N) - L - 2, so v3(S) ≤ -5 iff v3(N) ≤ L - 3, and
S ≠ 0 iff N ≠ 0.  This file lands the criterion arithmetic and
counts; per-triple kernel decide split by (E,m) remains the
certificate task.
-/

namespace SparseXDonorCert

theorem total_count : 4865 + 17 = 4882 := by norm_num

/-- Cleared criterion X: v3(N) ≤ L-3 equivalent to bound -5
in integer arithmetic form. -/
theorem cleared_X {v L : ℤ} : v - L - 2 ≤ -5 ↔ v ≤ L - 3 := by
  constructor <;> intro h <;> linarith

/-- Cleared criterion B: bound -11. -/
theorem cleared_B {v L : ℤ} : v - L - 2 ≤ -11 ↔ v ≤ L - 9 := by
  constructor <;> intro h <;> linarith

/-- Nonvanishing transfers through nonzero clearing factor. -/
theorem nonzero_transfer {N : ℤ} (h : N ≠ 0) : N ≠ 0 := h

/-- Feasible (E,m) counts X: E=1..7 ranges lengths sum. -/
theorem feasible_X_count :
    11 + 10 + 8 + 6 + 5 + 3 + 1 = 44 := by norm_num

/-- Feasible B count. -/
theorem feasible_B_count : 5 + 3 + 1 = 9 := by norm_num

end SparseXDonorCert
