import Mathlib

/-!
Ray-40 standard subclass residue lifts (exact, abstract assembly).

Source part `lean-84d08f5165b0`. This file proves only the exact
residue-class arithmetic behind the stated subclass correction:
* `w % 256 = 36` lifts to exactly `36` or `292` mod 512;
* `w % 512 = 36` lifts to exactly `36, 548, 1060, 1572` mod 2048,
  and `w % 512 = 292` lifts to exactly `292, 804, 1316, 1828`
  mod 2048;
* combined, `w % 256 = 36` is exactly the eight listed classes
  mod 2048;
* menu support union bound: a finite union of menus has
  cardinality at most the sum of the menu cardinalities.

NOT established here: that the actual ray-40 parent satisfies
`w = 36 mod 256`, the mod-512 Shield / mod-2048 Interior
identifications, the `c` slope ratio, or descent impossibility
mod `3^9`. Those remain explicit open links. Neither open Collatz
step (`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.Ray40SubclassLifts

/-- `36 mod 256` lifts to exactly `36` and `292` mod 512. -/
theorem mod256_iff (w : ℕ) :
    w % 256 = 36 ↔ w % 512 = 36 ∨ w % 512 = 292 := by
  omega

/-- `36 mod 512` lifts to exactly four classes mod 2048. -/
theorem mod512_36_iff (w : ℕ) :
    w % 512 = 36 ↔
      w % 2048 = 36 ∨ w % 2048 = 548 ∨ w % 2048 = 1060 ∨ w % 2048 = 1572 := by
  omega

/-- `292 mod 512` lifts to exactly four classes mod 2048. -/
theorem mod512_292_iff (w : ℕ) :
    w % 512 = 292 ↔
      w % 2048 = 292 ∨ w % 2048 = 804 ∨ w % 2048 = 1316 ∨ w % 2048 = 1828 := by
  omega

/-- Combined: `36 mod 256` is exactly eight classes mod 2048. -/
theorem mod256_lifts (w : ℕ) :
    w % 256 = 36 ↔
      w % 2048 = 36 ∨ w % 2048 = 292 ∨ w % 2048 = 548 ∨ w % 2048 = 804 ∨
      w % 2048 = 1060 ∨ w % 2048 = 1316 ∨ w % 2048 = 1572 ∨ w % 2048 = 1828 := by
  omega

/-- Menu support union bound. -/
theorem menu_union_card_le {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (menu : ι → Finset α) :
    (s.biUnion menu).card ≤ ∑ i ∈ s, (menu i).card :=
  Finset.card_biUnion_le

end CollatzConjecture.Ray40SubclassLifts
