import Collatz.Community.Ledger.OddodHitDensity

/-! Companion (lean-e):
gap form of the single-creation criterion class B = 433 mod 729:
consecutive progression hits are exactly 729 apart with no hit
strictly between, and every progression hit satisfies ODDOD then
6 O steps below 4B - 1.
Below/Path at actual configurations NOT established by this alone. -/

namespace CollatzConjecture.OddodHitGap

open CollatzConjecture.OddodPattern CollatzConjecture.OddodResidueClass
  CollatzConjecture.OddodHitDensity

/-- Every progression hit has the below bound. -/
theorem progression_below (t : ℕ) :
    oIter 6 (dStep (oStep (dStep (dStep (oStep (9 * (433 + 729 * t) - 1)))))) <
      4 * (433 + 729 * t) - 1 :=
  residue_below (by omega)

/-- Consecutive progression hits are exactly `729` apart. -/
theorem progression_gap (t : ℕ) :
    (433 + 729 * (t + 1)) = (433 + 729 * t) + 729 := by
  ring

/-- No hit lies strictly between consecutive progression hits. -/
theorem no_hit_between {B t : ℕ} (h1 : 433 + 729 * t < B)
    (h2 : B < 433 + 729 * (t + 1)) : B % 729 ≠ 433 := by
  omega

/-- First hit is `433`, and it has the below bound. -/
theorem first_hit_below :
    oIter 6 (dStep (oStep (dStep (dStep (oStep (9 * 433 - 1)))))) <
      4 * 433 - 1 :=
  progression_below 0

end CollatzConjecture.OddodHitGap
