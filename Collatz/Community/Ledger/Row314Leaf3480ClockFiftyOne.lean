import Collatz.Community.Ledger.Row314EmptyHopLocal

/-!
# Leaf 3480 on the whole clock-51 candidate chart (part lean-d370c429acc0)

The part asks for literal `Local h 3480 v c` on the caller chart
`c = 6287851641407715730 + 6566248256706183168 * t`, and hence `¬Stalled` at every marked
target there, via the oneHelper helper clause. The chart is row 0 of
`Row314EmptyHopLocal.rows`: `c` and `9c - 1` meet with no hops after 51 shortcut steps, so
`Row314EmptyHopLocal.whole_local` already gives `Local h j v c` for every `h j v`. The
statements below are the requested ones, read off from it; the helper route
(`Used 3480` and `¬Shield` of the helper owner) is not needed.
-/

namespace CollatzConjecture.Row314Leaf3480ClockFiftyOne

open Row314FloorSourceJointFrontier (Local Stalled)
open Row314NestedSiblingRule (Mark)

/-- Literal `Local h 3480 v c` on the whole clock-51 chart, every `t h v`. -/
theorem local_3480 (t h v : ℕ) :
    Local h 3480 v (6287851641407715730 + 6566248256706183168 * t) :=
  Row314EmptyHopLocal.whole_local t h 3480 v

/-- Every marked target of the clock-51 chart is not `Stalled`. -/
theorem not_stalled {extra : ℕ → Prop} (t : ℕ)
    (mark : Mark extra (6287851641407715730 + 6566248256706183168 * t)) :
    ¬Stalled extra (6287851641407715730 + 6566248256706183168 * t) :=
  Row314EmptyHopLocal.whole_not_stalled t mark

/-- Pointwise form on the chart, as a set of callers. -/
theorem local_3480_of_mem {c : ℕ} (hc : ∃ t, c = 6287851641407715730 + 6566248256706183168 * t)
    (h v : ℕ) : Local h 3480 v c := by
  obtain ⟨t, rfl⟩ := hc
  exact local_3480 t h v

end CollatzConjecture.Row314Leaf3480ClockFiftyOne
