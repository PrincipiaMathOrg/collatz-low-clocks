import Mathlib
import Collatz.Community.Ledger.TriplingResidualShortReturn

/-! # The depth-three given-parent node on the row `B = 10 + 144k` (n-b7b10cd6d8)

On the row `B = 10 + 144 k` the depth-three centre is `(6B - 1) mod 27 = 5`, the canonical
`inverse_prefix 3 5` word has `g = 13`, `z = 1477`, and `s = (6B - 1)/27 = 2 + 32 k`.
The node `1477 + 8192 (2 + 32 k)` has an odd tower exactly when `3 ∣ k`: depth three is the
first depth at which the given-parent tower is nonempty on the row. -/

namespace CollatzConjecture.GivenParentDepthThree

open Function TriplingSparseWitness TriplingSparseObstruction

/-- The depth-three node reaches `6B - 1` in thirteen shortcut steps. -/
theorem depth_three_node (k : ℕ) :
    shortcutStep^[13] (1477 + 2 ^ 13 * (2 + 32 * k)) = 6 * (10 + 144 * k) - 1 := by
  have e := shortcutIterate_add_pow 13 1477 (2 + 32 * k)
  rw [e, show shortcutStep^[13] 1477 = 5 by decide, show shortcutSlope 13 1477 = 27 by decide]
  omega

/-- The depth-three node has an odd tower exactly when `3 ∣ k`. -/
theorem depth_three_tower_iff (k : ℕ) :
    3 ∣ 1477 + 2 ^ 13 * (2 + 32 * k) + 1 ↔ k % 3 = 0 := by
  norm_num
  omega

end CollatzConjecture.GivenParentDepthThree
