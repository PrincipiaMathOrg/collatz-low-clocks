import Mathlib

/-! # Tower lengths of the depth-three given-parent node (n-b7b10cd6d8)

On the row `B = 10 + 144 k` the depth-three node is `1477 + 2^13 (2 + 32 k)`
(`GivenParentDepthThree.depth_three_node`). Its tower length is at least
`1, 2, 3, 4` exactly on `k ≡ 0 (3)`, `k ≡ 3 (9)`, `k ≡ 12 (27)`, `k ≡ 39 (81)`:
each further step of the tower costs one more ternary digit of `k`. -/

namespace CollatzConjecture.GivenParentDepthThreeTowers

theorem node_succ (k : ℕ) : 1477 + 2 ^ 13 * (2 + 32 * k) + 1 = 17862 + 262144 * k := by ring

theorem tower_one (k : ℕ) : 3 ∣ 1477 + 2 ^ 13 * (2 + 32 * k) + 1 ↔ k % 3 = 0 := by
  rw [node_succ]; omega

theorem tower_two (k : ℕ) : 9 ∣ 1477 + 2 ^ 13 * (2 + 32 * k) + 1 ↔ k % 9 = 3 := by
  rw [node_succ]; omega

theorem tower_three (k : ℕ) : 27 ∣ 1477 + 2 ^ 13 * (2 + 32 * k) + 1 ↔ k % 27 = 12 := by
  rw [node_succ]; omega

theorem tower_four (k : ℕ) : 81 ∣ 1477 + 2 ^ 13 * (2 + 32 * k) + 1 ↔ k % 81 = 39 := by
  rw [node_succ]; omega

end CollatzConjecture.GivenParentDepthThreeTowers
