import Collatz.Community.Ledger.Row314MiddleFourCut
import Collatz.Community.Ledger.Row314MiddleFourParallel

/-! Instantiation of `Row314MiddleFourCut` with the landed parallel-helper
payments `Row314MiddleFourParallel.Cell32Form1/2/3.full32` and
`Cell15Form2.full15` (kelvinleung, n-d525d4700b; hosted sha cda7cfa309db,
0 sorry). The first component of each `full32`/`full15` conjunction is the
payment at the unchanged `Row314MiddleFootprints.weight L`; the joint-weight
component is not needed for this chain.

Result: one unconditional iff removing cells 26/29/33, the cell-19 Kept
progression, all of cell 27, and the four parallel progressions (three deep
cell-32 classes mod `3^20`, one cell-15 branch) from the companion-five
callback, plus the open-steps equivalence. A still-uncovered Kept cell-32
caller has `q = 48768888 mod 129140163`
(`Row314MiddleFourCut.kept32_shallow_of_not_covered`). -/

namespace CollatzConjecture.Row314MiddleFourCutParallel
open Row314MiddleFourCut (FourPaid Remaining)

/-- The four landed parallel payments, in `FourPaid` shape. -/
theorem fourPaid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) : FourPaid L P :=
  Row314MiddleFourCut.fourPaid_of_paid L
    (fun k => (Row314MiddleFourParallel.Cell32Form1.full32 inv L k).1)
    (fun k => (Row314MiddleFourParallel.Cell32Form2.full32 inv L k).1)
    (fun k => (Row314MiddleFourParallel.Cell32Form3.full32 inv L k).1)
    (fun k => (Row314MiddleFourParallel.Cell15Form2.full15 inv L k).1)

/-- The combined cut, unconditional: `MiddleCrossedThree.Remaining` iff the
residual with the four parallel progressions also removed, at the unchanged
Middle weight. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) :
    MiddleCrossedThree.Remaining L P ↔ Remaining L P :=
  Row314MiddleFourCut.remaining_iff inv L (fourPaid inv L)

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Both open steps iff the combined residual. -/
theorem open_steps_iff_remaining {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314MiddleFourCut.open_steps_iff_remaining big (fourPaid invariant L)

#print axioms fourPaid
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314MiddleFourCutParallel
