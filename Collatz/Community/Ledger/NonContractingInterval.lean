import Collatz.Community.Ledger.NonContractingDensity

/-!
# Non-contracting starts in an arbitrary initial segment

Extends `NonContractingDensity.card_noncontract` from full periods to every
initial segment `[0, X)`: at most `(X / 2^m + 1) * 3^m / 2^⌈5m/8⌉` starts below `X`
are non-contracting at step `m` (that is, satisfy `2^m ≤ 3^(odd m n)`).
For `X ≥ 2^m` this is at most `2 X 3^m / 2^(m + ⌈5m/8⌉)`, a share below `2 · 0.973^m`.
-/

namespace CollatzConjecture.NonContractingInterval

open Finset CollatzConjecture.NonContractingDensity

theorem card_noncontract_lt (m X : ℕ) :
    ((range X).filter (fun n => 2 ^ m ≤ 3 ^ odd m n)).card * 2 ^ ((5 * m + 7) / 8)
      ≤ (X / 2 ^ m + 1) * 3 ^ m := by
  have hX : X ≤ 2 ^ m * (X / 2 ^ m + 1) := by
    have := Nat.lt_mul_div_succ X (show 0 < 2 ^ m by positivity)
    omega
  calc ((range X).filter (fun n => 2 ^ m ≤ 3 ^ odd m n)).card * 2 ^ ((5 * m + 7) / 8)
      ≤ ((range (2 ^ m * (X / 2 ^ m + 1))).filter (fun n => 2 ^ m ≤ 3 ^ odd m n)).card
          * 2 ^ ((5 * m + 7) / 8) := by
        apply Nat.mul_le_mul_right
        exact card_le_card (filter_subset_filter _ (range_mono hX))
    _ ≤ (X / 2 ^ m + 1) * 3 ^ m := card_noncontract m _

/-- Real-valued share bound on full periods: the fraction of non-contracting starts
in `[0, 2^m N)` is at most `(3 / 2^(13/8))^m`, stated without roots as
`count * 2^m * 2^⌈5m/8⌉ ≤ (2^m N) * 3^m`. -/
theorem share_noncontract (m N : ℕ) :
    ((range (2 ^ m * N)).filter (fun n => 2 ^ m ≤ 3 ^ odd m n)).card
        * (2 ^ m * 2 ^ ((5 * m + 7) / 8)) ≤ (2 ^ m * N) * 3 ^ m := by
  have := card_noncontract m N
  calc _ = 2 ^ m * (((range (2 ^ m * N)).filter (fun n => 2 ^ m ≤ 3 ^ odd m n)).card
          * 2 ^ ((5 * m + 7) / 8)) := by ring
    _ ≤ 2 ^ m * (N * 3 ^ m) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

/-- Non-vacuity: below `X = 1000`, at step `m = 10` the bound gives at most
`(1000/1024 + 1) * 3^10 / 2^7 = 461` (rounded down), and the exact count is `165`. -/
example : ((range 1000).filter (fun n => 2 ^ 10 ≤ 3 ^ odd 10 n)).card = 165 := by
  decide +kernel

end CollatzConjecture.NonContractingInterval
