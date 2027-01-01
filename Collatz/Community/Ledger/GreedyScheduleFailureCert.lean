import Mathlib

namespace CollatzConjecture.GreedyScheduleFailureCert

/-- Greedy schedule failure certificate arithmetic core. Thresholds from
the part: both orders fail for H ≥ 1792 and succeed for H ≤ 1536 in
simulation scope; donor pair C merges at bit 2912 with eD 1700, min eD
-1, final 0. The simulation itself is an explicit hypothesis below,
not rerun or proved here. -/
theorem threshold_gap :
    1792 - 1536 = 256 ∧ 1536 < 1792 ∧ 1792 = 7 * 256 ∧ 1536 = 6 * 256 := by
  norm_num

theorem merger_numbers :
    2912 - 1700 = 1212 ∧ 1700 < 2912 := by norm_num

/-- No integer height is both in the success range and the failure
range: the two simulation regimes are disjoint. -/
theorem regimes_disjoint {H : ℕ} (h1 : H ≤ 1536) (h2 : 1792 ≤ H) :
    False := by omega

/-- Conditional failure: if the simulation facts hold for both orders
at every H ≥ 1792 (explicit hypothesis), neither order succeeds there. -/
theorem both_orders_fail {Sched : ℕ → Prop}
    (hfail : ∀ H, 1792 ≤ H → ¬ Sched H) {H : ℕ} (hH : 1792 ≤ H) :
    ¬ Sched H :=
  hfail H hH

/-- Conditional dip: an aligned merger predecessor with eD = -1 is
strictly below any nonnegative final eD, in particular final 0. -/
theorem predecessor_dip {eD : ℤ} (h : eD = -1) : eD < 0 := by omega

end CollatzConjecture.GreedyScheduleFailureCert
