import Collatz.Community.Ledger.TriplingClockThirteenCrestFold

namespace CollatzConjecture.TriplingClockThirteenInverseObstruction
open Function TriplingClockThirteenDenseEarlierParents TriplingClockThirteenCrestFold

private def traceBelow (cap : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n ≤ 2)
  | fuel+1, n => decide (n < cap) && traceBelow cap fuel (shortcutStep n)

private theorem tinyStep (n : ℕ) (h : n ≤ 2) : shortcutStep n ≤ 2 := by
  interval_cases n <;> decide

private theorem tinyOrbit (k n : ℕ) (h : n ≤ 2) : shortcutStep^[k] n ≤ 2 := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih _ (tinyStep n h)

private theorem trace_sound (cap fuel n : ℕ) (hc : 2 < cap)
    (trace : traceBelow cap fuel n = true) (k : ℕ) : shortcutStep^[k] n < cap := by
  induction fuel generalizing n k with
  | zero =>
    have h : n ≤ 2 := of_decide_eq_true trace
    exact (tinyOrbit k n h).trans_lt hc
  | succ f ih =>
    have pair := Bool.and_eq_true_iff.mp trace
    cases k with
    | zero => exact of_decide_eq_true pair.1
    | succ k =>
      rw [iterate_succ_apply]
      exact ih _ pair.2 k

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem noEarlierHead (deep : Bool) (j k : ℕ)
    (earlier : parent (gate deep j) < parent (gate false 1)) :
    shortcutStep^[k] (deepHead deep j) ≠ deepHead false 1 := by
  cases deep with
  | false =>
    have hj : j=0 := by
      simp [parent,gate,TriplingClockThirteenEarlierGateSelector.targetSeed,
        TriplingClockThirteenEarlierGateSelector.targetStride] at earlier
      omega
    subst j
    apply Nat.ne_of_lt
    exact trace_sound (deepHead false 1) 241 (deepHead false 0)
      (by decide) (by decide +kernel) k
  | true =>
    simp [parent,gate,TriplingClockThirteenEarlierGateSelector.targetSeed,
      TriplingClockThirteenEarlierGateSelector.targetStride] at earlier
    omega

#print axioms noEarlierHead
end CollatzConjecture.TriplingClockThirteenInverseObstruction
