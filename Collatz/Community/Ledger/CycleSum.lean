import Mathlib
import Collatz.Community.Ledger.SignedPairs

/-!
# Orbit-sum identity: `S = 2 S_odd + K` on cycles

`step2`: `2 T y = y + (y mod 2)(2y + 1)`.
`sum_identity`: `2 ∑_{i<ℓ} x_{i+1} = ∑_{i<ℓ} x_i + 2 ∑_{i<ℓ} [x_i odd] x_i + J`.
`cycle_sum`: on a periodic point (`T^p x = x`, `K` odd steps), with `S = ∑_{i<p} x_i` and
`S_odd = ∑_{i<p} [x_i odd] x_i`: `S = 2 S_odd + K`. Sign-sensitive: for `3x - 1` it reads
`S = 2 S_odd - K`. In particular `S > 2 S_odd` on every positive `3x + 1` cycle.
-/

namespace CollatzConjecture.CycleSum


open Finset CollatzConjecture.SignedPrefixGate

theorem step2 (y : ℕ) : 2 * shortcutStep y = y + (y % 2) * (2 * y + 1) := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [TenHalvingMerger.step_of_even h, h]; omega
  · rw [TenHalvingMerger.step_of_odd h, h]; omega

theorem sum_identity (ℓ x : ℕ) :
    2 * ∑ i ∈ range ℓ, shortcutStep^[i + 1] x =
      ∑ i ∈ range ℓ, shortcutStep^[i] x +
        2 * ∑ i ∈ range ℓ, (shortcutStep^[i] x % 2) * shortcutStep^[i] x + oddCount ℓ x := by
  rw [SignedPairs.oddCount_eq_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply', step2]
  ring

theorem cycle_sum {p x : ℕ} (hx : shortcutStep^[p] x = x) :
    ∑ i ∈ range p, shortcutStep^[i] x =
      2 * ∑ i ∈ range p, (shortcutStep^[i] x % 2) * shortcutStep^[i] x + oddCount p x := by
  have h := sum_identity p x
  have hs : ∑ i ∈ range p, shortcutStep^[i + 1] x = ∑ i ∈ range p, shortcutStep^[i] x := by
    have h1 := sum_range_succ (fun i => shortcutStep^[i] x) p
    have h2 := sum_range_succ' (fun i => shortcutStep^[i] x) p
    simp only [hx, Function.iterate_zero, id] at h1 h2
    omega
  rw [hs] at h
  omega

end CollatzConjecture.CycleSum
