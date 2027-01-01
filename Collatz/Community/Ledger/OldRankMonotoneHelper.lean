import Mathlib

namespace CollatzConjecture.OldRankMonotoneHelper

/-- Value-monotonicity of the old price pays a merger helper below `B`:
if `old` is strictly value-monotone and `c < B` with `c ≡ 1 (mod 9)`,
then `old c < old B`. The monotonicity hypothesis is the exact remaining
dependency for the concrete weight `Row314CrossedFloorBatchCriterion.weight`;
a meeting below `B` alone does not supply the paired-helper predicate `Q c`. -/
theorem old_lt_of_value_mono (old : ℕ → ℕ)
    (hmono : ∀ a b : ℕ, a < b → old a < old b)
    (c B : ℕ) (hcB : c < B) (hc9 : c % 9 = 1) :
    old c < old B :=
  hmono c B hcB

end CollatzConjecture.OldRankMonotoneHelper
