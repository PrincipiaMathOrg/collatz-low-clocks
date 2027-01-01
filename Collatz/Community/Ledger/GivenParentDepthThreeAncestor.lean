import Mathlib
import Collatz.Community.Ledger.TriplingResidualShortReturn

/-! # The depth-three given-parent ancestor on `B = 10 + 432 j` (n-b7b10cd6d8)

On the subrow `k = 3 j` of `B = 10 + 144 k` (`GivenParentDepthThree.depth_three_tower_iff`),
the depth-three node has a tower of length one, and the resulting ancestor of the upper arm is
`Y = 11907 + 2^19 j`: `T^15 Y = 9B - 1` (one tower step, thirteen prefix steps, one last step).
It is never paid at the original price: `196609 Y ≥ B` for every `j`. -/

namespace CollatzConjecture.GivenParentDepthThreeAncestor

open Function TriplingSparseWitness TriplingSparseObstruction

/-- The explicit depth-three ancestor of the upper arm. -/
theorem ancestor (j : ℕ) :
    shortcutStep^[15] (11907 + 2 ^ 15 * (16 * j)) = 9 * (10 + 432 * j) - 1 := by
  have e := shortcutIterate_add_pow 15 11907 (16 * j)
  rw [e, show shortcutStep^[15] 11907 = 89 by decide,
    show shortcutSlope 15 11907 = 243 by decide]
  omega

/-- The same ancestor, written as `11907 + 2^19 j`. -/
theorem ancestor' (j : ℕ) :
    shortcutStep^[15] (11907 + 2 ^ 19 * j) = 9 * (10 + 432 * j) - 1 := by
  rw [show 11907 + 2 ^ 19 * j = 11907 + 2 ^ 15 * (16 * j) by ring]
  exact ancestor j

/-- It is never paid at the original price. -/
theorem not_paid (j : ℕ) : ¬ 196609 * (11907 + 2 ^ 19 * j) < 10 + 432 * j := by
  norm_num
  omega

end CollatzConjecture.GivenParentDepthThreeAncestor
