import Mathlib
import Collatz.Community.Ledger.OneHalvingTower

/-!
# Where the gap-two failure of the short exits can lie below `m`

Setting of `TwoHalvingSector.odd_residual` and `OneHalvingSector.residual`: `m + 5 = 2^(3h) u`,
`N = 3^(2h) u`, and a first failure gives `P z` and `¬P (9z + 2)` with `4z + 1 = B`.
Route (B) of part m-7a4f2b67a920 asks when `9z + 2 < m`, so that `First` is contradicted.

* `two_above`: two halvings, `N = 2^(i+4) v + 1`, `B = 3^(i+1) v`. If `h ≥ 8`, then `m < 9z + 2`
  for every `i`.
* `one_above`: one halving, `N = 2^(k+2) s + 3`, `B = 3^k s`. If `h ≥ 5`, then `m < 9z + 2`
  for every `k`.
* `sharp_two`, `sharp_one`: the thresholds are exact. At `h = 7`, `u = 57` (two halvings,
  `i = 0`) and at `h = 4`, `u = 7` (one halving, `k = 0`) the value `9z + 2` lies below `m`.

So route (B) can only act at `h ≤ 7`. There `MinusFiveSmallHeights.small_heights` (`h ≤ 9`,
odd `u`) already gives `P m` directly. For `h ≥ 10` neither applies.
-/

namespace CollatzConjecture.MinusFiveGapRange

open OneHalvingTower (pow_eight pow_nine)

theorem gap_eight {h : ℕ} (hh : 8 ≤ h) : 64 * 8 ^ h ≤ 27 * 9 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    rw [pow_succ, pow_succ]
    calc 64 * (8 ^ h * 8) = (64 * 8 ^ h) * 8 := by ring
      _ ≤ (27 * 9 ^ h) * 8 := Nat.mul_le_mul_right 8 ih
      _ ≤ (27 * 9 ^ h) * 9 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 27 * (9 ^ h * 9) := by ring

theorem gap_five {h : ℕ} (hh : 5 ≤ h) : 16 * 8 ^ h ≤ 9 * 9 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    rw [pow_succ, pow_succ]
    calc 16 * (8 ^ h * 8) = (16 * 8 ^ h) * 8 := by ring
      _ ≤ (9 * 9 ^ h) * 8 := Nat.mul_le_mul_right 8 ih
      _ ≤ (9 * 9 ^ h) * 9 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 9 * (9 ^ h * 9) := by ring

/-- **Two halvings above height seven.** -/
theorem two_above {m h u i v z : ℕ} (hh : 8 ≤ h)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (i + 4) * v + 1)
    (hz : 3 ^ (i + 1) * v = 4 * z + 1) : m < 9 * z + 2 := by
  rw [pow_eight] at g
  rw [pow_nine, show 2 ^ (i + 4) * v = 16 * (2 ^ i * v) by ring] at hN
  rw [show 3 ^ (i + 1) * v = 3 * (3 ^ i * v) by ring] at hz
  have xy : 2 ^ i * v ≤ 3 ^ i * v :=
    Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by norm_num) i)
  have gu : 64 * (8 ^ h * u) ≤ 27 * (9 ^ h * u) := by
    calc 64 * (8 ^ h * u) = (64 * 8 ^ h) * u := by ring
      _ ≤ (27 * 9 ^ h) * u := Nat.mul_le_mul_right u (gap_eight hh)
      _ = 27 * (9 ^ h * u) := by ring
  omega

/-- **One halving above height four.** -/
theorem one_above {m h u k s z : ℕ} (hh : 5 ≤ h)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (k + 2) * s + 3)
    (hz : 3 ^ k * s = 4 * z + 1) : m < 9 * z + 2 := by
  rw [pow_eight] at g
  rw [pow_nine, show 2 ^ (k + 2) * s = 4 * (2 ^ k * s) by ring] at hN
  have xy : 2 ^ k * s ≤ 3 ^ k * s :=
    Nat.mul_le_mul_right s (Nat.pow_le_pow_left (by norm_num) k)
  have gu : 16 * (8 ^ h * u) ≤ 9 * (9 ^ h * u) := by
    calc 16 * (8 ^ h * u) = (16 * 8 ^ h) * u := by ring
      _ ≤ (9 * 9 ^ h) * u := Nat.mul_le_mul_right u (gap_five hh)
      _ = 9 * (9 ^ h * u) := by ring
  omega

/-- The two-halving threshold is exact: `h = 7`, `u = 57`, `i = 0`, `v = 17039327`. -/
theorem sharp_two :
    2 ^ (3 * 7) * 57 = 119537659 + 5 ∧ 3 ^ (2 * 7) * 57 = 2 ^ (0 + 4) * 17039327 + 1 ∧
      17039327 % 2 = 1 ∧ 3 ^ (0 + 1) * 17039327 = 4 * 12779495 + 1 ∧
      9 * 12779495 + 2 < 119537659 := by
  norm_num

/-- The one-halving threshold is exact: `h = 4`, `u = 7`, `k = 0`, `s = 11481`. -/
theorem sharp_one :
    2 ^ (3 * 4) * 7 = 28667 + 5 ∧ 3 ^ (2 * 4) * 7 = 2 ^ (0 + 2) * 11481 + 3 ∧
      11481 % 2 = 1 ∧ 3 ^ 0 * 11481 = 4 * 2870 + 1 ∧ 9 * 2870 + 2 < 28667 := by
  norm_num

#print axioms gap_eight
#print axioms gap_five
#print axioms two_above
#print axioms one_above
#print axioms sharp_two
#print axioms sharp_one

end CollatzConjecture.MinusFiveGapRange
