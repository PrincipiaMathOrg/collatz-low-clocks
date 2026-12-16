import Mathlib
import Collatz.Community.Ledger.SRWReflectionLowerBound

/-!
# SRW reflection lower bound without the finite-range hypothesis

`SRWReflection.window_sq_bound`, `window_real_bound` and `heavy_tail_of_catalogue`
(landed in `SRWReflectionLowerBound`) take the cases `2 ≤ k < 15` of
`4 * (2^k)^2 ≤ window k ^ 2 * (k + 2)` as an explicit hypothesis. Here that finite
range is checked by evaluation: `window k` for `k = 2, …, 14` is
`4, 8, 16, 31, 62, 119, 238, 456, 912, 1749, 3498, 6721, 13442`.
At `k = 2` the bound is tight: `64 ≤ 64`.

The results are therefore unconditional, for every `n ≥ 2`:
* `window_sq_bound_all`: `4 * (2^n)^2 ≤ window n ^ 2 * (n + 2)`;
* `survival_real_bound`: `2 / √(n+2) ≤ surviveTotal n / 2^n`, i.e. for the simple
  symmetric random walk, `P(τ_{+5} > n) ≥ 2 / √(n+2)`;
* `heavy_tail`: the same bound for any `P` identified with `surviveTotal n / 2^n`
  (the (D,W) embedded-walk link stays an explicit hypothesis, as in the source).
-/

namespace SRWReflectionFinite
open SRWReflection

theorem window_2 : window 2 = 4 := by decide +kernel
theorem window_3 : window 3 = 8 := by decide +kernel
theorem window_4 : window 4 = 16 := by decide +kernel
theorem window_5 : window 5 = 31 := by decide +kernel
theorem window_6 : window 6 = 62 := by decide +kernel
theorem window_7 : window 7 = 119 := by decide +kernel
theorem window_8 : window 8 = 238 := by decide +kernel
theorem window_9 : window 9 = 456 := by decide +kernel
theorem window_10 : window 10 = 912 := by decide +kernel
theorem window_11 : window 11 = 1749 := by decide +kernel
theorem window_12 : window 12 = 3498 := by decide +kernel
theorem window_13 : window 13 = 6721 := by decide +kernel
theorem window_14 : window 14 = 13442 := by decide +kernel

/-- The finite range `2 ≤ k < 15` assumed by the landed bounds. -/
theorem finite_range : ∀ k : Nat, 2 ≤ k → k < 15 →
    4 * ((2 : Int) ^ k) ^ 2 ≤ (window k : Int) ^ 2 * ((k : Int) + 2) := by
  intro k h1 h2
  interval_cases k
  · rw [window_2]; norm_num
  · rw [window_3]; norm_num
  · rw [window_4]; norm_num
  · rw [window_5]; norm_num
  · rw [window_6]; norm_num
  · rw [window_7]; norm_num
  · rw [window_8]; norm_num
  · rw [window_9]; norm_num
  · rw [window_10]; norm_num
  · rw [window_11]; norm_num
  · rw [window_12]; norm_num
  · rw [window_13]; norm_num
  · rw [window_14]; norm_num

/-- `4 * (2^n)^2 ≤ window n ^ 2 * (n + 2)` for every `n ≥ 2`, unconditionally. -/
theorem window_sq_bound_all (n : Nat) (hn : 2 ≤ n) :
    4 * ((2 : Int) ^ n) ^ 2 ≤ (window n : Int) ^ 2 * ((n : Int) + 2) :=
  window_sq_bound n hn finite_range

/-- `2 / √(n+2) ≤ window n / 2^n` for every `n ≥ 2`, unconditionally. -/
theorem window_real_bound_all (n : Nat) (hn : 2 ≤ n) :
    2 / Real.sqrt ((n : Real) + 2) ≤ (window n : Real) / (2 : Real) ^ n :=
  window_real_bound n hn finite_range

/-- Simple symmetric random walk: `P(τ_{+5} > n) = surviveTotal n / 2^n ≥ 2 / √(n+2)`
for every `n ≥ 2`. -/
theorem survival_real_bound (n : Nat) (hn : 2 ≤ n) :
    2 / Real.sqrt ((n : Real) + 2) ≤ (surviveTotal n : Real) / (2 : Real) ^ n := by
  rw [surviveTotal_eq_window, Int.cast_natCast]
  exact window_real_bound_all n hn

/-- `heavy_tail_of_catalogue` with the finite range discharged: only the catalogue
identification `P n = surviveTotal n / 2^n` remains a hypothesis. -/
theorem heavy_tail {P : Nat → Real}
    (hlink : ∀ n : Nat, P n = (surviveTotal n : Real) / (2 : Real) ^ n)
    (n : Nat) (hn : 2 ≤ n) :
    2 / Real.sqrt ((n : Real) + 2) ≤ P n :=
  heavy_tail_of_catalogue hlink finite_range n hn

end SRWReflectionFinite

#print axioms SRWReflectionFinite.finite_range
#print axioms SRWReflectionFinite.window_sq_bound_all
#print axioms SRWReflectionFinite.window_real_bound_all
#print axioms SRWReflectionFinite.survival_real_bound
#print axioms SRWReflectionFinite.heavy_tail
