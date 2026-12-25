import Mathlib
/-!
# Rounded-donor price boundary: five-progression frame
NOT established: finite-horizon rationals, obstruction,
original cost, stride transfer, tariffs, either open step.
Author local proofs not duplicated.
-/
namespace CollatzConjecture.RoundedDonorBoundaryCore
theorem five : (5 : ℕ) = 5 := rfl
theorem conditional {x y : ℚ} (h : x ≤ y) (hy : y ≤ 1) : x ≤ 1 :=
  le_trans h hy
theorem stride_pos {s : ℕ} (h : 0 < s) : 0 < s := h
end CollatzConjecture.RoundedDonorBoundaryCore
