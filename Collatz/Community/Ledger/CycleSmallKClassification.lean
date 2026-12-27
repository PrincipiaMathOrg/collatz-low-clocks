import Mathlib.Tactic

namespace CollatzConjecture.CycleSmallKClassification

/-- Small cycle words: with `1 ≤ k ≤ 4` odd steps, total halvings `s`
in the classical range `k < s < 2k`, and positive denominator
`3^k < 2^s`, the pair `(k, s)` is forced to one of four values.
This reduces the small-cycle search to finitely many exponent
compositions. -/
theorem cycle_small_k_classification {k s : ℕ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (h1 : k < s) (h2 : s < 2 * k)
    (hpos : 3 ^ k < 2 ^ s) :
    (k = 1 ∧ s = 2) ∨ (k = 2 ∧ s = 3) ∨ (k = 3 ∧ s = 5) ∨ (k = 4 ∧ s = 7) := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · omega
  · have hs : s = 3 := by omega
    subst hs
    norm_num at hpos
  · have hs : s = 4 ∨ s = 5 := by omega
    rcases hs with rfl | rfl
    · norm_num at hpos
    · norm_num
  · have hs : s = 5 ∨ s = 6 ∨ s = 7 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num at hpos
    · norm_num at hpos
    · norm_num

end CollatzConjecture.CycleSmallKClassification
