import Collatz.Community.Ledger.Row314CrossedMiddleInventory

/-! Six whole crossed cells `v ∈ {19,22,26,27,29,33}` removed together from the
companion-five callback of `MiddleCrossedThree.Remaining`, at the unchanged weight
`Row314MiddleFootprints.weight L`, with the height-one branch and all earlier cuts unchanged.

Payments: `Row314CrossedMiddleInventory.six_paid` (cell 19 by `Row314MiddleFull19Cut.paid` and
`CrossedKept2629.paid_of_not_kept`, cell 22 by `Row314MiddleComplete22.kept_paid`, cells
26/27/29/33 by `MiddleCrossed27.four_paid`). After that cut no parent `B v q` with `v` among
the six is left (`rest_six`).

The same pattern with `Row314CrossedMiddleInventory.paid_except` also removes cells 15 and 32
except the explicit `Pending` classes. Any eight-cell parent left in that residual is
`Pending` (`rest_eight`). -/

namespace CollatzConjecture.Row314MiddleSixCells
open Original54Crossed (B)
open Row314CrossedMiddleInventory (Six Eight Pending)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Callers in the six whole cells. -/
def SixCells (b : ℕ) : Prop := ∃ v q, Six v ∧ b = B v q
/-- Callers in the eight cells, off the pending classes. -/
def EightPaid (b : ℕ) : Prop := ∃ v q, Eight v ∧ ¬Pending v q ∧ b = B v q

abbrev Remaining := MiddleCrossed27.WithCut SixCells
abbrev RemainingEight := MiddleCrossed27.WithCut EightPaid

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ Remaining L P := by
  apply MiddleCrossed27.cut_iff (cut:=SixCells)
  rintro _ ⟨v,q,six,rfl⟩
  exact Row314CrossedMiddleInventory.six_paid inv L v q six

theorem rest_six {b : ℕ} (rest : MiddleCrossed27.Rest SixCells b) {v : Fin 36} {q : ℕ}
    (six : Six v) : b ≠ B v q :=
  fun eq => rest.2 ⟨v,q,six,eq⟩

theorem remaining_eight_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ RemainingEight L P := by
  apply MiddleCrossed27.cut_iff (cut:=EightPaid)
  rintro _ ⟨v,q,eight,off,rfl⟩
  exact Row314CrossedMiddleInventory.paid_except inv L v q eight off

theorem rest_eight {b : ℕ} (rest : MiddleCrossed27.Rest EightPaid b) {v : Fin 36} {q : ℕ}
    (eight : Eight v) (eq : b = B v q) : Pending v q := by
  by_contra off
  exact rest.2 ⟨v,q,eight,off,eq⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans (remaining_iff invariant L)

theorem open_steps_iff_remaining_eight {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingEight L ReachesOne :=
  (MiddleCrossedThree.open_steps_iff_remaining big).trans (remaining_eight_iff invariant L)

#print axioms remaining_iff
#print axioms rest_six
#print axioms remaining_eight_iff
#print axioms rest_eight
#print axioms open_steps_iff_remaining
#print axioms open_steps_iff_remaining_eight
end CollatzConjecture.Row314MiddleSixCells
