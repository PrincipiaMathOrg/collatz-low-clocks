import Mathlib
import Collatz.Community.Ledger.ClockThreeThreeFiveLimit

/-! # The Free clock-three rows `(3;2,5)` and `(3;3,5)`: common `x ≡ 2 (mod 9)` germ

Part of lean-c73f086bb3cf (n-2fc3fddad2).  For the two `D = 5`, `g = 3` rows:

* `(3;2,5)`: `u = 115 + 144 k`, `B = 4 u = 460 + 576 k`, `243 u = 1 + 8 v`, `v = 3493 + 4374 k` odd,
  `u → O O H H → x = 65 + 81 k`, and `v = 54 x − 17`; receiver `x / 8`: `8 ∣ x → 38 (x/8) < B`.
* `(3;3,5)` (landed in `ClockThreeThreeFiveLimit`): `x = 20 + 81 k`, receiver `x / 4`.
* `x_two_mod_nine`: in both rows `x = 2 + 9 w` (`w = 7 + 9k`, resp. `w = 2 + 9k`).
* `minus17_word`: the complete `−17` word `O O O O H O O O H H H` multiplies the slope of
  `v = 54 x − 17` by `3^7 / 2^11` on `2^11 ∣ x`: `T^[11] (54 x − 17) = 54 (3^7 x / 2^11) − 17`. -/

namespace CollatzConjecture.ClockThreeTwoFiveRow

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  have e : Even n := Nat.even_iff.mpr h
  simp [shortcutStep, e]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  have e : ¬Even n := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h
  simp [shortcutStep, e]

/-- Physical coordinates of `(3;2,5)`. -/
theorem coords (k : ℕ) :
    460 + 576 * k = 4 * (115 + 144 * k) ∧ (115 + 144 * k) % 2 = 1 ∧
    (460 + 576 * k) % 9 = 1 ∧ 243 * (115 + 144 * k) = 1 + 8 * (3493 + 4374 * k) ∧
    (3493 + 4374 * k) % 2 = 1 ∧ 3493 + 4374 * k + 17 = 54 * (65 + 81 * k) := by
  omega

/-- The lower arm of `(3;2,5)`: `u → O O H H → x`. -/
theorem lower_arm (k : ℕ) : shortcutStep^[4] (115 + 144 * k) = 65 + 81 * k := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  rw [step_odd (n := 115 + 144 * k) (by omega),
    show (3 * (115 + 144 * k) + 1) / 2 = 173 + 216 * k by omega,
    step_odd (n := 173 + 216 * k) (by omega),
    show (3 * (173 + 216 * k) + 1) / 2 = 260 + 324 * k by omega,
    step_even (n := 260 + 324 * k) (by omega),
    show (260 + 324 * k) / 2 = 130 + 162 * k by omega,
    step_even (n := 130 + 162 * k) (by omega)]
  omega

/-- The strict receiver `x / 8` of `(3;2,5)`. -/
theorem lower_paid (k : ℕ) (h : (65 + 81 * k) % 8 = 0) :
    38 * ((65 + 81 * k) / 8) < 460 + 576 * k := by
  omega

/-- `x / 4` is not a receiver for `(3;2,5)` (already at `k = 7`, where `4 ∣ x`). -/
theorem quarter_not_paid : (65 + 81 * 7) % 4 = 0 ∧ ¬ 38 * ((65 + 81 * 7) / 4) < 460 + 576 * 7 := by
  decide

/-- Both `D = 5`, `g = 3` rows reach `x ≡ 2 (mod 9)`. -/
theorem x_two_mod_nine (k : ℕ) :
    65 + 81 * k = 2 + 9 * (7 + 9 * k) ∧ 20 + 81 * k = 2 + 9 * (2 + 9 * k) := by
  omega

/-- The complete `−17` word on the upper arm `v = 54 x − 17`, `x = 2^11 y`, `y ≥ 1`:
eleven steps, seven odd, slope multiplied by `3^7 / 2^11`. -/
theorem minus17_word (y : ℕ) (hy : 1 ≤ y) :
    shortcutStep^[11] (54 * (2 ^ 11 * y) - 17) = 54 * (3 ^ 7 * y) - 17 := by
  have h := ClockThreeThreeFiveLimit.minus17_tracks 1 y hy
  rw [Nat.mul_one, Nat.mul_one] at h
  rw [show 54 * (2 ^ 11 * y) = 54 * 2 ^ 11 * y by ring,
    show 54 * (3 ^ 7 * y) = 54 * 3 ^ 7 * y by ring]
  exact h

#print axioms coords
#print axioms lower_arm
#print axioms lower_paid
#print axioms quarter_not_paid
#print axioms x_two_mod_nine
#print axioms minus17_word

end CollatzConjecture.ClockThreeTwoFiveRow
