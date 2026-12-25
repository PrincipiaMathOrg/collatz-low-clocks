import Mathlib
/-!
# Candidate+congruence pass-sum tail: rational core
1.2411e-3 = 12411/10000000 < 1.25e-3 = 125/100000 exact.
NOT established: injection, Pass counts, hockey-stick
weights, sum/tail bounds, either open step.
-/
namespace CollatzConjecture.PassSumTailCore
theorem bound_lt : (12411 : ℚ) / 10000000 < 125 / 100000 := by norm_num
theorem tail_small : (71 : ℚ) / 100000000 < 1 / 1000000 := by norm_num
theorem conditional {x : ℚ} (h : x ≤ 12411 / 10000000) :
    x < 125 / 100000 := lt_of_le_of_lt h bound_lt
theorem hockey_pos {D U : ℕ} (h : U - 1 ≤ D + U - 7) :
    0 < Nat.choose (D + U - 7) (U - 1) := Nat.choose_pos h
end CollatzConjecture.PassSumTailCore
