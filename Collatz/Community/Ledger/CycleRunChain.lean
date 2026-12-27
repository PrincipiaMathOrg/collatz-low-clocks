import Mathlib
import Collatz.Community.Ledger.SegmentRunChain

/-!
# (U′) for positive cycles (n-8b5095fe8f)

`T = shortcutStep`, `δ = log₂ 3`. If `0 < x`, `T^p x = x` with `p > 0`, and `x` is the minimum of
its cycle, then with `K = odds p x` (odd steps) and `m = runs p x` (odd runs),
`K ≤ (δ^m - 1)/(δ - 1) · log₂(x + 1)`.
-/

namespace CollatzConjecture.CycleRunChain

open Function SegmentRunChain

theorem min_odd {x : ℕ} (hx : 0 < x) (hmin : ∀ i, x ≤ shortcutStep^[i] x) : x % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have := hmin 1
    rw [iterate_one, TenHalvingMerger.step_of_even h] at this
    omega
  · exact h

theorem pred_even {x p : ℕ} (hp : 0 < p) (hcyc : shortcutStep^[p] x = x)
    (hmin : ∀ i, x ≤ shortcutStep^[i] x) : shortcutStep^[p - 1] x % 2 = 0 := by
  set w := shortcutStep^[p - 1] x
  have hw : shortcutStep w = x := by
    show shortcutStep (shortcutStep^[p - 1] x) = x
    rw [← iterate_succ_apply' shortcutStep (p - 1) x, show (p - 1).succ = p by omega, hcyc]
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · exact h
  · exfalso
    have hwx : x ≤ w := hmin (p - 1)
    rw [TenHalvingMerger.step_of_odd h] at hw
    omega

theorem cycle_chain {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (hcyc : shortcutStep^[p] x = x)
    (hmin : ∀ i, x ≤ shortcutStep^[i] x) :
    (odds p x : ℝ) ≤ (Real.logb 2 3 ^ runs p x - 1) / (Real.logb 2 3 - 1) *
      Real.logb 2 ((x : ℝ) + 1) := by
  have ho := min_odd hx hmin
  exact segment_chain p x ho hp (by rw [hcyc]; exact ho) (pred_even hp hcyc hmin)

end CollatzConjecture.CycleRunChain
