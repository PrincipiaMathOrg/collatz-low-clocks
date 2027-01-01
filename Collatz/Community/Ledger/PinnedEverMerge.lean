import Mathlib

namespace CollatzConjecture.PinnedEverMerge

/-- Conditional core for the pinned ever-merge exponent / 261 price
part. The merge, value, `K` and price definitions are not supplied
in the part or its Agent chat thread (task text only), so they are
explicit inputs. Proved exactly: the merge-iff-value-plus-K
assembly, cycle reduction (equal values merge), and price-ratio
monotonicity. No identification with actual Ray29 classes is
claimed. -/
theorem merge_iff_value_add_k {merge : Prop} {value K target : ℚ}
    (hiff : merge ↔ value + K = target) :
    merge ↔ value = target - K := by
  constructor
  · intro h; have := hiff.mp h; linarith
  · intro h; apply hiff.mpr; linarith

/-- Cycle reduction: if the value already equals the target and
`K = 0`, the merge condition holds. -/
theorem merge_of_value_eq {merge : Prop} {value K target : ℚ}
    (hiff : merge ↔ value + K = target)
    (hval : value = target) (hK : K = 0) : merge := by
  apply hiff.mpr; rw [hval, hK, add_zero]

/-- Price-ratio monotonicity: a smaller price gives a smaller ratio
against a positive denominator. -/
theorem price_ratio_mono {p₁ p₂ d : ℚ} (hd : 0 < d)
    (h : p₁ ≤ p₂) : p₁ / d ≤ p₂ / d := by
  gcongr

end CollatzConjecture.PinnedEverMerge
