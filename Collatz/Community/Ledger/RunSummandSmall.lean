import Mathlib

/-!
# The correction term of a run is small relative to the total

With `2^D (y' + 1) = 3^t b + (2^D - 1)` (`RunRecursion.run_recursion`, `D ≥ 1`),
`(y' + 1) (2^D - 1) < 3^t b + (2^D - 1)`: the correction `C = 2^D - 1` is less than a
`1/(y'+1)` share of the total (Rossi n-5f80078fa9 §4,
`C_j / (3^(t_j) b_j + C_j) = (1 - 2^(-D_j)) / (y_(j+1) + 1)`).
-/

namespace CollatzConjecture.RunSummandSmall

theorem share_lt {y' t b D : ℕ} (h : 2 ^ D * (y' + 1) = 3 ^ t * b + (2 ^ D - 1)) :
    (y' + 1) * (2 ^ D - 1) < 3 ^ t * b + (2 ^ D - 1) := by
  rw [← h]
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have : (y' + 1) * (2 ^ D - 1) + (y' + 1) = (y' + 1) * 2 ^ D := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [mul_comm (2 ^ D)]
  omega

end CollatzConjecture.RunSummandSmall
