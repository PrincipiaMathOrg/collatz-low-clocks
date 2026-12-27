import Mathlib
/-!
# Ten-trit alphabet: constant arithmetic core
1823/1000 strict bound frame; 39366 letters named.
NOT established: digit recurrence, WalletTritCapacity,
counts/Kraft mass, either open step.
-/
namespace CollatzConjecture.TenTritAlphabetCore
theorem const_bounds : (9 : ℚ) / 5 < 1823 / 1000 ∧
    (1823 : ℚ) / 1000 < 19 / 10 := by norm_num
theorem letters : (39366 : ℕ) = 2 * 19683 := by norm_num
theorem conditional {x : ℚ} (h : x ≤ 1823 / 1000) : x < 19 / 10 :=
  lt_of_le_of_lt h const_bounds.2
end CollatzConjecture.TenTritAlphabetCore
