import Collatz.Community.Ledger.ThreeRow314OwnHeightOneLeaves1

/-! # Gate-helper size ratios for the 147 own-height-one leaves (S6 unfolding audit)

Every gate helper form in `leaves0` has slope at most `2^15` times the source
slope, and at least 1658 of the 1663 gates have slope strictly larger than the
source slope.  Hence one-level composition terminals are overwhelmingly above
the caller `B` (Shield threshold `terminal < B` fails), while staying far below
the Floor threshold `2^30 * B` on size alone.
-/

namespace CollatzConjecture.ThreeRow314OwnHeightOneCertificates
open ThreeHeightSixGateCertificates (Leaf Gate)

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-- All gate slopes lie in `(source slope, 2^15 * source slope]`, with the
five exceptions counted separately below. -/
theorem gate_slope_le :
    leaves0.all (fun l => l.gates.all (fun g =>
      decide (g.form.slope ≤ 32768 * (Leaf.source1 l).slope))) = true := by
  decide +kernel

/-- Exactly 1663 gates across the 147 leaves. -/
theorem gate_count :
    (leaves0.map (fun l => l.gates.length)).sum = 1663 := by
  decide +kernel

/-- Exactly 1658 gates have slope strictly above the source slope, so their
terminals exceed the caller for all sufficiently large parameters. -/
theorem gate_slope_gt_count :
    (leaves0.map (fun l => (l.gates.filter (fun g =>
      decide ((Leaf.source1 l).slope < g.form.slope))).length)).sum = 1658 := by
  decide +kernel

/-- Gate helper constants are row-224 (`244 mod 288`) or row-303
(`91 mod 144`) forms: 1279 and 384 respectively, none on row 314. -/
theorem gate_row_counts :
    (leaves0.map (fun l => (l.gates.filter (fun g =>
      decide (g.form.constant % 288 = 244))).length)).sum = 1279 ∧
    (leaves0.map (fun l => (l.gates.filter (fun g =>
      decide (g.form.constant % 144 = 91))).length)).sum = 384 := by
  decide +kernel

#print axioms gate_slope_le
#print axioms gate_count
#print axioms gate_slope_gt_count
#print axioms gate_row_counts
end CollatzConjecture.ThreeRow314OwnHeightOneCertificates
