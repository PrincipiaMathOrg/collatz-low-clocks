import Mathlib
/-!
# Uniform ballot bound: prefix arithmetic core
Chat: two-arm upgrade noted by author. NOT established:
87 affine lines, stopping envelope, ballot bound,
transport, either open step.
-/
namespace CollatzConjecture.BallotBoundCore
theorem prefix_pos {a R : ℕ} (h : R ≤ a) (hR : 0 < R) : 0 < a := by omega
theorem thirds {n : ℕ} : n / 3 ≤ n := Nat.div_le_self n 3
theorem conditional {x y z : ℚ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  le_trans h1 h2
theorem lines87 : (87 : ℕ) = 3 * 29 := by norm_num
end CollatzConjecture.BallotBoundCore
