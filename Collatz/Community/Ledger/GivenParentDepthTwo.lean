import Mathlib
import Collatz.Community.Ledger.TriplingResidualShortReturn

/-! # The depth-two given-parent node on the row `B = 10 + 144k` (n-b7b10cd6d8)

On the row `B = 10 + 144 k` the depth-two centre is `(6B - 1) mod 9 = 5`, the canonical
`inverse_prefix 2 5` word has `g = 9`, `z = 277`, and `s = (6B - 1)/9 = 6 + 96 k`.
So the node is `277 + 512 (6 + 96 k)`, which is `≡ 2 (mod 3)`: the depth-two tower is empty
on the whole row, as is the depth-one tower (`GivenParentDepthOne`). -/

namespace CollatzConjecture.GivenParentDepthTwo

open Function TriplingSparseWitness TriplingSparseObstruction

/-- The depth-two node reaches `6B - 1` in nine shortcut steps. -/
theorem depth_two_node (k : ℕ) :
    shortcutStep^[9] (277 + 2 ^ 9 * (6 + 96 * k)) = 6 * (10 + 144 * k) - 1 := by
  have e := shortcutIterate_add_pow 9 277 (6 + 96 * k)
  rw [e, show shortcutStep^[9] 277 = 5 by decide, show shortcutSlope 9 277 = 9 by decide]
  omega

/-- The depth-two node has no odd tower on the row. -/
theorem depth_two_no_tower (k : ℕ) : ¬ 3 ∣ 277 + 2 ^ 9 * (6 + 96 * k) + 1 := by
  norm_num
  omega

end CollatzConjecture.GivenParentDepthTwo
