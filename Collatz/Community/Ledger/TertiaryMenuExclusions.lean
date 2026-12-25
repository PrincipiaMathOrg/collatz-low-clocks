import Mathlib

namespace CollatzConjecture.TertiaryMenuExclusions

open Finset

/-- Of `69` finite base inputs, `63` tertiary exclusions leave at most
`6` non-excluded inputs in the counting model. Base census and
exclusion inputs are explicit hypotheses. -/
theorem remaining_inputs {ι : Type*} [DecidableEq ι]
    (base excluded : Finset ι)
    (hbase : base.card = 69)
    (hexcluded : excluded ⊆ base)
    (hcard : excluded.card = 63) :
    (base \ excluded).card = 6 := by
  rw [Finset.card_sdiff_of_subset hexcluded, hbase, hcard]

/-- Exponent transfer inequality from the part statement: `3m ≥ K-4`
implies `K ≤ 3m+4`, so fixed `m` bounds the exponent `K`. -/
theorem exponent_bound {m K : ℤ} (h : K - 4 ≤ 3 * m) :
    K ≤ 3 * m + 4 := by
  omega

/-- Finite cyclic menu exhaustion: if every menu item is excluded, no
menu item can supply the required purchase. Menu exclusion is an
explicit hypothesis. -/
theorem menu_cannot_purchase {item : Type*}
    (menu : Finset item)
    (purchases : item → Prop)
    (hexcluded : ∀ i ∈ menu, ¬ purchases i) :
    ¬ ∃ i ∈ menu, purchases i := by
  rintro ⟨i, hi, hp⟩
  exact hexcluded i hi hp

/-- Odd-denominator residue separation: an odd denominator cannot be
divisible by `2`. -/
theorem odd_denominator_not_even {d : ℕ} (hd : d % 2 = 1) :
    ¬ 2 ∣ d := by
  omega

end CollatzConjecture.TertiaryMenuExclusions
