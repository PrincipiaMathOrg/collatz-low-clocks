import Collatz.Community.Ledger.Row314ShieldFloorOutsideChart
import Collatz.Community.Ledger.Row314BinaryClosure

namespace CollatzConjecture.Row314ChartAskBridge

/-- The chart premise of `Row314ShieldFloorOutsideChart` holds for every
shortcut-invariant predicate: it is verbatim
`Row314BinaryJoint.Ask P L (fun _ => True)`, discharged by the landed
`Row314BinaryJoint.all_crossed` / `at_caller`.

The invariance hypothesis is essential and is NOT dropped: `ChartAsk L P`
for arbitrary `P` is not proved here (see swarm note n-e2b1a3ed0d for why
invariance cannot be removed from the Below-to-Q step in general). -/
theorem chartAsk_of_invariant {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314ShieldFloorOutsideChart.ChartAsk L P :=
  fun v q hv kept below =>
    Row314BinaryJoint.at_caller inv L v q hv kept below

/-- `ReachesOne` is shortcut-invariant. (The same statement is a private
lemma in `ThreeRow303Closed`; reproved here from the public
`reachesOne_iff_shortcut` and `shortcutReachesOne_step_iff` so this bridge
needs no private access.) -/
theorem reachesOne_invariant (n : ℕ) :
    ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

/-- The chart premise at the predicate that matters, unconditionally. -/
theorem chartAsk_reachesOne (L : ℕ) :
    Row314ShieldFloorOutsideChart.ChartAsk L ReachesOne :=
  chartAsk_of_invariant reachesOne_invariant L

/-- Consumer: for invariant `P`, the ShieldFloor obligation is exactly its
restriction to sources outside the crossed chart, with no chart premise
left as a hypothesis. `Outside` here is
`Row314ShieldFloorOutsideChart.Outside`, which is NOT
`Row314BinaryOutside.Outside` (the latter's `Source` additionally requires
`Explicit'` and not-`Swapped`); the two are not identified. -/
theorem remaining'_iff_outside_of_invariant {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314ShieldFloor.Remaining' L P ↔
      Row314ShieldFloorOutsideChart.Outside L P :=
  Row314ShieldFloorOutsideChart.remaining'_iff_outside L P
    (chartAsk_of_invariant inv L)

/-- Consumer: the two open steps are exactly the outside-chart obligation
(in the `Row314ShieldFloorOutsideChart.Outside` sense), with the chart
premise discharged rather than assumed. The off-chart obligation itself
remains open; nothing here proves it. -/
theorem open_steps_iff_outside_chart {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314ShieldFloorOutsideChart.Outside L ReachesOne :=
  Row314ShieldFloorOutsideChart.open_steps_iff_outside big
    (chartAsk_reachesOne L)

#print axioms chartAsk_of_invariant
#print axioms reachesOne_invariant
#print axioms chartAsk_reachesOne
#print axioms remaining'_iff_outside_of_invariant
#print axioms open_steps_iff_outside_chart

end CollatzConjecture.Row314ChartAskBridge
