import Mathlib

/-!
Lower-H16 mark removal: exact anchors and assembly core
(explicit hypotheses).

Source part `lean-8be88ba05a27`. The part states: integrate
`Lower16OwnerDeletion.no_mark` and `.no_callback` (note
n-48a6d94c65) after `Lower16NodeShape.selected` and eight-chart
Shield geometry; verify the exact `Residual.notPaid`
contradiction at `h`, including `z = 93 mod 243` on every dyadic
subprogression and the 31 additional original-price rows; the
author's receipt book has passed its first 32 literal entries.

This file proves only the exact anchors and assembly:
* `93 % 81 = 12`, `93 % 9 = 3`, and `32 + 31 = 63` total literal
  entries (exact-verified);
* `z % 243 = 93` implies `z % 81 = 12` and `z % 9 = 3` on every
  subprogression (residue refinement);
* assembly: if `no_mark` and `no_callback` hold for a mark
  (deletion-lemma input, explicit hypotheses), then that mark
  yields neither a mark nor a callback.

NOT established here: `Lower16OwnerDeletion.no_mark` /
`.no_callback`, `Lower16NodeShape.selected`, eight-chart Shield
geometry, the `Residual.notPaid` contradiction, or the receipt
book entries. Neither open Collatz step (`noDivergentOrbit`,
`noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.LowerH16MarkCore

/-- Exact anchors. -/
theorem anchors : 93 % 81 = 12 ∧ 93 % 9 = 3 ∧ 32 + 31 = 63 := by
  norm_num

/-- Residue refinement from mod 243. -/
theorem z_refine {z : ℕ} (hz : z % 243 = 93) :
    z % 81 = 12 ∧ z % 9 = 3 := by
  constructor <;> omega

/-- Assembly from deletion-lemma hypotheses. -/
theorem no_mark_no_callback {α : Type*} (mark callback : α → Prop)
    (hno_mark : ∀ a, ¬ mark a) (hno_callback : ∀ a, ¬ callback a)
    (a : α) : ¬ mark a ∧ ¬ callback a :=
  ⟨hno_mark a, hno_callback a⟩

end CollatzConjecture.LowerH16MarkCore
