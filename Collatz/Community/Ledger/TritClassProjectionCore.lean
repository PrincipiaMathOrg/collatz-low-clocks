import Mathlib
/-!
# Seven trit classes projection: count arithmetic core
NOT established: staged cells/pay/source, header progression,
20502 table, Foot exclusion, either open step. Ten numeric
cells not redone per goal.
-/
namespace CollatzConjecture.TritClassProjectionCore
theorem counts : (20502 : ℕ) = 2 * 10251 ∧ (2748 : ℕ) = 4 * 687 := by norm_num
theorem seven_lt : (7 : ℕ) < 20502 := by norm_num
theorem conditional {n : ℕ} (h : 20502 ≤ n) : 7 ≤ n := by omega
end CollatzConjecture.TritClassProjectionCore
