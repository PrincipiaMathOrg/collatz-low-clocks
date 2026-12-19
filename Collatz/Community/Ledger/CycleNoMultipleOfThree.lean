import Mathlib
import Collatz.Community.Ledger.ThreeDivBackward

/-! # No multiple of 3 on a shortcut cycle

By `ThreeDivBackward.eq_pow_mul_of_three_dvd`, `3 ∣ T^n x` forces `x = 2^n T^n x`.  On a cycle
`T^n x = x` with `n ≥ 1` this gives `x = 2^n x`, so `x = 0`.  Hence a positive periodic point is
never divisible by 3, and neither is any point of its orbit. -/

namespace CollatzConjecture.CycleNoMultipleOfThree


open ThreeDivBackward

theorem not_three_dvd {x n : ℕ} (hn : 0 < n) (hx : 0 < x) (hc : shortcutStep^[n] x = x) :
    ¬ 3 ∣ x := by
  intro h3
  have e := eq_pow_mul_of_three_dvd x n (by rw [hc]; exact h3)
  rw [hc] at e
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  nlinarith

/-- Every point of a positive cycle avoids the multiples of 3. -/
theorem orbit_not_three_dvd {x n : ℕ} (hn : 0 < n) (hx : 0 < x) (hc : shortcutStep^[n] x = x)
    (i : ℕ) : ¬ 3 ∣ shortcutStep^[i] x := by
  have hc' : shortcutStep^[n] (shortcutStep^[i] x) = shortcutStep^[i] x := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hc]
  by_cases h0 : shortcutStep^[i] x = 0
  · -- `T 0 = 0`, so the orbit of `x` would stay at `0` and could not return to `x > 0`.
    have hz : ∀ j, shortcutStep^[j] 0 = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        simp [shortcutStep]
    exfalso
    have hper : ∀ k, shortcutStep^[k * n] x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hc, ih]
    have hle : i ≤ i * n := Nat.le_mul_of_pos_right i hn
    have := hper i
    rw [show i * n = (i * n - i) + i by omega, Function.iterate_add_apply, h0, hz] at this
    omega
  · exact not_three_dvd hn (Nat.pos_of_ne_zero h0) hc'

end CollatzConjecture.CycleNoMultipleOfThree
