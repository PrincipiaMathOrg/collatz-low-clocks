import Mathlib
import Collatz.Community.Ledger.OneHalvingTower

/-!
# No first failure on the signed minus-five line below height ten

Setting of `PowerPairedEcho.residual`: `m + 5 = 2^(3h) u`, `N = 3^(2h) u`, here with `u` odd.
After `3h` steps `m` reaches `N - 5`, which is even, and one more step gives `(N - 5)/2`. Since
`3 ∣ N`, the odd number `w = N/3 - 2 = 3^(2h-1) u - 2` has `T w = (N - 5)/2` as well. And
`w < m` exactly when `3^(2h-1) < 8^h` (up to the constant), that is for `h ≤ 9`.

* `side_step`: `T (c u - 2) = T (3 c u - 5)` for odd `c u ≥ 3`.
* `side_meet`: `T^(3h+1) m = T w` for every `h ≥ 1` and odd `u`.
* `small_heights`: if `1 ≤ h ≤ 9` and `u` is odd, every shortcut-invariant label true below
  `m` is true at `m`. So a first failure on this line with odd cofactor has `h ≥ 10`.

This covers both cofactor sectors `u ≡ 1` and `u ≡ 3 mod 4` and subsumes
`OneHalvingLowHeights.low_heights` (`h ≤ 3`, `u ≡ 3 mod 4`). For `h ≥ 10`, `w > m`.
Note n-91b2812b46.
-/

namespace CollatzConjecture.MinusFiveSmallHeights

open Function
open OneHalvingTower (exit_m)

theorem side_step {x : ℕ} (hx : 3 ≤ x) (o : x % 2 = 1) :
    shortcutStep (x - 2) = shortcutStep (3 * x - 5) := by
  rw [shortcutStep_of_mod_two_eq_one (n := x - 2) (by omega),
    shortcutStep_of_mod_two_eq_zero (n := 3 * x - 5) (by omega)]
  omega

theorem side_meet {m h u : ℕ} (hh : 1 ≤ h) (hu : u % 2 = 1)
    (g : m + 5 = 2 ^ (3 * h) * u) :
    shortcutStep^[3 * h + 1] m = shortcutStep (3 ^ (2 * h - 1) * u - 2) := by
  have hu0 : 0 < u := by omega
  have c3 : 3 ≤ 3 ^ (2 * h - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (2 * h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx : 3 ≤ 3 ^ (2 * h - 1) * u := le_trans c3 (Nat.le_mul_of_pos_right _ hu0)
  have o : (3 ^ (2 * h - 1) * u) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hu]; norm_num
  have e3 : 3 ^ (2 * h) * u = 3 * (3 ^ (2 * h - 1) * u) := by
    rw [← mul_assoc, ← pow_succ', show 2 * h - 1 + 1 = 2 * h by omega]
  rw [iterate_succ_apply', exit_m hu0 g, e3, side_step hx o]

theorem height_gap {h : ℕ} (hh : 1 ≤ h) (h9 : h ≤ 9) : 3 ^ (2 * h - 1) + 4 ≤ 2 ^ (3 * h) := by
  interval_cases h <;> norm_num

/-- **Small heights.** On the signed minus-five line with odd cofactor and `1 ≤ h ≤ 9`,
every shortcut-invariant label true below `m` is true at `m`. -/
theorem small_heights {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u : ℕ} (hh : 1 ≤ h) (h9 : h ≤ 9) (hu : u % 2 = 1)
    (g : m + 5 = 2 ^ (3 * h) * u) (early : ∀ y, 0 < y → y < m → P y) : P m := by
  have hu0 : 0 < u := by omega
  have c3 : 3 ≤ 3 ^ (2 * h - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (2 * h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx : 3 ≤ 3 ^ (2 * h - 1) * u := le_trans c3 (Nat.le_mul_of_pos_right _ hu0)
  have b := Nat.mul_le_mul_right u (height_gap hh h9)
  rw [add_mul] at b
  have hu4 : 4 ≤ 4 * u := by omega
  rw [invariantLabel_iterate f (3 * h + 1) m, side_meet hh hu g, ← f]
  exact early _ (by omega) (by omega)

#print axioms side_step
#print axioms side_meet
#print axioms height_gap
#print axioms small_heights

end CollatzConjecture.MinusFiveSmallHeights
