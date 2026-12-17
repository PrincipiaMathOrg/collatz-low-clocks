import Collatz.Community.Ledger.PureGradeBookExtra
import Collatz.Community.Ledger.PureGradeBookBase

/-! Block 002 of the pairwise disjointness of the flipped two-clock
pure-grade book extra (`PureGradeBookExtra`, 1546 rows) and its
disjointness from the landed same-clock base (`PureGradeBookBase`,
1538 rows). Ternary grade classes `first mod stride` (stride a power
of 3) are disjoint iff the `first` residues differ modulo the smaller
stride; `disjointPair'` checks that with a single reduction modulo
the smaller stride. Split by block because the whole-book decide
timed out / ran out of memory on the build server.

Serves `noDivergentOrbit`/`noNontrivialCycle` through the row-224
clause of `PureCurrentResidualRank.criterion` via
`PureGradeBookAffordability.criterion`; discharges neither live
row314 callback. -/

namespace CollatzConjecture.PureGradeBookExtraDisjoint002

def disjointPair' (a b : Zero81HeightThreeCells.Cell) : Bool :=
  if a.stride ≤ b.stride then b.first % a.stride != a.first % a.stride
  else a.first % b.stride != b.first % b.stride

/-- Every block-002 extra grade class is disjoint from every other
extra grade class. -/
theorem pairwise_disjoint :
    (PureGradeBookExtra002.rows.all fun a => PureGradeBookExtra.rows.all fun b =>
      decide (a = b) || disjointPair' a b) = true := by
  decide +kernel

/-- Every block-002 extra grade class is disjoint from every base
grade class. -/
theorem disjoint_base :
    (PureGradeBookExtra002.rows.all fun a => PureGradeBookBase.rows.all fun b =>
      disjointPair' a b) = true := by
  decide +kernel

#print axioms pairwise_disjoint
#print axioms disjoint_base

end CollatzConjecture.PureGradeBookExtraDisjoint002
