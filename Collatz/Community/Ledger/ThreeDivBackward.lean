import Mathlib
import Collatz.Community.Ledger.ShortcutPreimage

/-! # Multiples of 3 have only the doubling backward ray

If `3 ∣ T y` then `y = 2 T y` (an odd `y` has `T y ≡ 2 (mod 3)`), and so `3 ∣ y`.  Iterating:
`3 ∣ T^k y` forces `y = 2^k T^k y`.  Hence the depth-`k` backward set of a multiple of 3 is the
single point `2^k n`. -/

namespace CollatzConjecture
namespace ThreeDivBackward


open ShortcutPreimage

theorem eq_two_mul_of_three_dvd {y : ℕ} (h : 3 ∣ shortcutStep y) : y = 2 * shortcutStep y := by
  have e := (eq_iff y (shortcutStep y)).mp rfl
  omega

theorem three_dvd_of_three_dvd_step {y : ℕ} (h : 3 ∣ shortcutStep y) : 3 ∣ y := by
  rw [eq_two_mul_of_three_dvd h]; exact Dvd.dvd.mul_left h 2

theorem shortcut_even' {m : ℕ} : shortcutStep (2 * m) = m := by
  rw [FourXPlusOneChain.shortcut_even (by omega)]; omega

/-- `3 ∣ T^k y` forces `y = 2^k T^k y`. -/
theorem eq_pow_mul_of_three_dvd (y : ℕ) :
    ∀ k, 3 ∣ shortcutStep^[k] y → y = 2 ^ k * shortcutStep^[k] y
  | 0, _ => by simp
  | k + 1, h => by
    rw [Function.iterate_succ_apply'] at h ⊢
    have e := eq_two_mul_of_three_dvd h
    have h3 := three_dvd_of_three_dvd_step h
    calc y = 2 ^ k * shortcutStep^[k] y := eq_pow_mul_of_three_dvd y k h3
      _ = 2 ^ k * (2 * shortcutStep (shortcutStep^[k] y)) := by rw [← e]
      _ = 2 ^ (k + 1) * shortcutStep (shortcutStep^[k] y) := by ring

/-- For `3 ∣ n`, the depth-`k` backward set of `n` is `{2^k n}`. -/
theorem preimage_eq (n k : ℕ) (hn : 3 ∣ n) :
    {y | shortcutStep^[k] y = n} = {2 ^ k * n} := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have := eq_pow_mul_of_three_dvd y k (h ▸ hn)
    rw [h] at this; exact this
  · rintro rfl
    clear hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc,
        shortcut_even' ]
      exact ih

end ThreeDivBackward
end CollatzConjecture
