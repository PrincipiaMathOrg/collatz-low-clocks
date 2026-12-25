import Mathlib

/- Exact multi-tau union e4/e5/e6 d24: abstract core.
Staged slice of lean-3cc34ead6b49. The exact union computation,
larger best-N, same-pool gain/orientation split data and replay are
NOT established here. This file proves the monotone-union layer:
nested e4 ⊆ e5 ⊆ e6 families have monotone union cardinalities, the
total gain decomposes as gain(e5 over e4) + gain(e6 over e5), an
orientation split partitions gain exactly, and the exact rational
arithmetic baseline 470540/1000000 + gain 162600/1000000 =
633140/1000000. Collatz is not proved; neither open step is
discharged. -/

namespace CollatzConjecture.MultiTauUnionCore

variable {α : Type} [DecidableEq α]

/-- Monotone unions: e4 ⊆ e5 ⊆ e6 gives card monotonicity. -/
theorem union_card_mono {E4 E5 E6 : Finset α}
    (h45 : E4 ⊆ E5) (h56 : E5 ⊆ E6) :
    E4.card ≤ E5.card ∧ E5.card ≤ E6.card ∧ E4.card ≤ E6.card :=
  ⟨Finset.card_le_card h45, Finset.card_le_card h56,
    Finset.card_le_card (h45.trans h56)⟩

/-- Gain decomposition over ℚ: total gain e6-e4 splits at e5. -/
theorem gain_decomp (m4 m5 m6 : ℚ) :
    m6 - m4 = (m5 - m4) + (m6 - m5) := by ring

/-- Orientation split: gain = gain₊ + gain₋ exactly, and each part
is at most the total when both are nonnegative. -/
theorem orientation_split {g gp gm : ℚ} (h : g = gp + gm)
    (hp : 0 ≤ gp) (hm : 0 ≤ gm) : gp ≤ g ∧ gm ≤ g := by
  constructor <;> linarith

/-- Exact sampler arithmetic: baseline two-helper exact mass
470540/1000000 plus e6 gain 162600/1000000 equals 633140/1000000,
and the gain is positive. -/
theorem sampler_arithmetic :
    (470540 : ℚ) / 1000000 + 162600 / 1000000 = 633140 / 1000000 ∧
    (0 : ℚ) < 162600 / 1000000 := by
  constructor <;> norm_num

/-- Deeper union bound: union of e4/e5/e6 nested families is e6. -/
theorem nested_union_eq {E4 E5 E6 : Finset α}
    (h45 : E4 ⊆ E5) (h56 : E5 ⊆ E6) : E4 ∪ E5 ∪ E6 = E6 := by
  rw [Finset.union_eq_right.mpr h45, Finset.union_eq_right.mpr h56]

end CollatzConjecture.MultiTauUnionCore
