import Mathlib

/-! # Longer towers of the depth-three given-parent node (n-b7b10cd6d8)

Continues `GivenParentDepthThreeTowers`: the tower of the depth-three node
`1477 + 2^13 (2 + 32 k)` has length at least 5 exactly on `k ≡ 39 (243)` and at least 6
exactly on `k ≡ 282 (729)`; the classes are nested. -/

namespace CollatzConjecture.GivenParentDepthThreeTowersLong

theorem node_succ (k : ℕ) : 1477 + 2 ^ 13 * (2 + 32 * k) + 1 = 17862 + 262144 * k := by ring

theorem tower_five (k : ℕ) : 243 ∣ 1477 + 2 ^ 13 * (2 + 32 * k) + 1 ↔ k % 243 = 39 := by
  rw [node_succ]; omega

theorem tower_six (k : ℕ) : 729 ∣ 1477 + 2 ^ 13 * (2 + 32 * k) + 1 ↔ k % 729 = 282 := by
  rw [node_succ]; omega

theorem tower_six_nested (k : ℕ) (h : k % 729 = 282) : k % 243 = 39 := by omega

end CollatzConjecture.GivenParentDepthThreeTowersLong
