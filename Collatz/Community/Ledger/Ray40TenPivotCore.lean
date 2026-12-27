import Mathlib

/-!
Ray-40 ten-pivot eight-gate lower bound: exact anchors and
certificate-assembly core (explicit hypotheses).

Source part `lean-580581480d2c`. The part states: for the original
5,135 RayPackedForms and the ten explicit 2-adic normalized port
colorings (note n-46c4356f51), no fixed `H` of at most eight
indices joins all ten buyer terminal pairs; the positive
nine-entry witness and its original price already passed check
`9184cd4f94974e4ea699fca0e6fc49fc`.

This file proves only the exact anchors and assembly:
* `8 < 9 ≤ 10` and `5135 = 5 * 13 * 79` (exact-verified), so the
  positive nine-entry witness is strictly above the eight-gate
  bound and below the ten-pair count;
* assembly: if a sound checker rejects every index set `H` with
  `H.card ≤ 8` as joining all ten pairs (finite cut/solver
  certificate input, explicit hypothesis), then no such `H`
  joins all ten pairs; and any joining `H` has `9 ≤ H.card`.

NOT established here: the 5,135-form census, the ten colorings,
the finite cut/solver certificate or its checker soundness, the
nine-entry witness price, or identification with the actual
ray-40 buyer pairs. Neither open Collatz step
(`noDivergentOrbit`, `noNontrivialCycle`) is discharged.
-/

namespace CollatzConjecture.Ray40TenPivotCore

/-- Exact anchors. -/
theorem anchors : 8 < 9 ∧ 9 ≤ 10 ∧ 5135 = 5 * 13 * 79 := by
  norm_num

/-- Assembly from a sound-certificate hypothesis. -/
theorem no_eight_gate {α : Type*} (joinsAll : Finset α → Prop)
    (hcert : ∀ H : Finset α, H.card ≤ 8 → ¬ joinsAll H)
    (H : Finset α) (hH : joinsAll H) :
    9 ≤ H.card := by
  by_contra h
  push_neg at h
  exact hcert H (by omega) hH

end CollatzConjecture.Ray40TenPivotCore
