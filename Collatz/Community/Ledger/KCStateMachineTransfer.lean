import Mathlib

namespace CollatzConjecture.KCStateMachineTransfer

/-- Conditional core: (k,c) state machine / threshold-4 strategy.
Transitions of n-ec82060109, coset forcing, cleanup batch and
strategy verification are explicit hypotheses; arithmetic
bounds assembly only. Neither callback discharged alone. -/
theorem excess_bound_assembly {excess G : ℤ}
    (h : excess ≤ 20) : excess - 2 * G ≤ 20 - 2 * G := by omega

theorem negative_excess {excess : ℤ} (h : excess ≤ -113) :
    excess < 0 := by omega

theorem range_888_2000 : 888 ≤ 2000 ∧ 2000 - 888 = 1112 := by norm_num

theorem merger_of_strategy {strategy merger : Prop}
    (h : strategy → merger) (hs : strategy) : merger := h hs

end CollatzConjecture.KCStateMachineTransfer
