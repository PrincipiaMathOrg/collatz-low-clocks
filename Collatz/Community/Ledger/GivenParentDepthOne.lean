import Mathlib
import Collatz.Community.Ledger.TriplingSparseUpperReceiver

/-! # The depth-one given-parent node is `4B - 1` (n-b7b10cd6d8)

At depth `h = 1` the canonical prefix node above `6B - 1` is `4B - 1`, one odd shortcut step
below it. Its odd tower has length `v_3(4B) = v_3(B)`, so on parents with `3 ∤ B` (all
`B = 10 + 144k`, which are `≡ 1 mod 9`) the depth-one tower is empty. -/

namespace CollatzConjecture.GivenParentDepthOne

open Function TriplingSparseWitness

/-- One odd shortcut step sends `4B - 1` to `6B - 1`. -/
theorem step_four_sub_one (B : ℕ) (hB : 1 ≤ B) : shortcutStep (4 * B - 1) = 6 * B - 1 := by
  rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- The depth-one node has no odd tower when `3 ∤ B`. -/
theorem no_tower_of_unit (B : ℕ) (hB : 1 ≤ B) (h3 : B % 3 ≠ 0) : ¬ 3 ∣ (4 * B - 1) + 1 := by
  omega

/-- Parents `B = 10 + 144 k` are `≡ 1 (mod 9)`, so their depth-one node has no odd tower. -/
theorem sparse_row_no_depth_one_tower (k : ℕ) : ¬ 3 ∣ (4 * (10 + 144 * k) - 1) + 1 := by
  omega

end CollatzConjecture.GivenParentDepthOne
