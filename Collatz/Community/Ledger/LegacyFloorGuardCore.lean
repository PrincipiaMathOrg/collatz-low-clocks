import Mathlib

/-!
Legacy Floor 25 classes survive guards, buyer price 1: core.

Source part `lean-9ed3c4e6093b`: cells 18, 20, 28, 31, 34,
five Foot127 q classes (`n-ff6efdf681` table);
`B % 2304 = 2098`, not Raised, Floor Keep, price 1,
`W (B s) = B s` for all `s`.  Agent chat: exact phase
classification landed in `Row314Original54LegacyFloor.lean`;
critic finite-book pushback noted — no Remaining claim.

This file proves exact residue anchors and assembly
mechanism, with table identification as hypotheses:
* `2098 % 2304 = 2098`, `2098 % 8 = 2`, `2098 % 9 = 1`,
  `2098 % 256 = 50`, exactly;
* the five cells are pairwise distinct;
* price-1 assembly: `W (B s) = B s` for all `s` from the
  stated hypothesis, and whole-class Paid exclusion
  interface (sparse cell-18 atoms excepted by hypothesis).

NOT established here: the `n-ff6efdf681` table, Special /
Six / Checked no-point, prior Paid whole-class exclusion,
or guard residues beyond the anchors.  Those are explicit
hypotheses / open links.  `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.LegacyFloorGuardCore

/-- Exact guard residue anchors for `B % 2304 = 2098`. -/
theorem residue_anchors :
    2098 % 2304 = 2098 ∧ 2098 % 8 = 2 ∧
    2098 % 9 = 1 ∧ 2098 % 256 = 50 := by
  norm_num

/-- The five legacy cells are pairwise distinct. -/
theorem cells_distinct :
    (18 : ℕ) ≠ 20 ∧ (18 : ℕ) ≠ 28 ∧ (18 : ℕ) ≠ 31 ∧
    (18 : ℕ) ≠ 34 ∧ (20 : ℕ) ≠ 28 ∧ (20 : ℕ) ≠ 31 ∧
    (20 : ℕ) ≠ 34 ∧ (28 : ℕ) ≠ 31 ∧ (28 : ℕ) ≠ 34 ∧
    (31 : ℕ) ≠ 34 := by
  norm_num

/-- Residue lifts: `B % 2304 = 2098` determines `B % 8`,
`B % 9` is not determined by 2304 alone, but `B % 256`
is: 2304 = 9 * 256. -/
theorem residue_lift {B : ℕ} (h : B % 2304 = 2098) :
    B % 256 = 50 ∧ B % 8 = 2 := by
  omega

/-- Price-1 assembly interface. -/
theorem price_one {W B : ℕ → ℕ}
    (h : ∀ s, W (B s) = B s) (s : ℕ) :
    W (B s) = B s :=
  h s

/-- Whole-class exclusion interface: no whole class is
Paid, under the stated hypothesis. -/
theorem no_whole_class_paid {α : Type*}
    (wholeClassPaid : α → Prop)
    (h : ∀ x, ¬ wholeClassPaid x) (x : α) :
    ¬ wholeClassPaid x :=
  h x

end CollatzConjecture.LegacyFloorGuardCore
