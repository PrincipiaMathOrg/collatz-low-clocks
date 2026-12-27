import Mathlib
import Collatz.Community.Ledger.NegativeParityWord

/-!
# Small images in the negative shell count (n-44e78e9066)

On nonnegative inputs the affine correction of `F` is nonpositive:
`2^t F^t(x) ≤ 3^h x` with `h` odd steps. A shell input `u < 6·2^t` with at most `j` odd steps
among its next `t` is therefore sent to a nonnegative integer below `6·3^j`.
-/

namespace CollatzConjecture.NegativeParityWord


theorem F_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ F x := by
  unfold F; split_ifs <;> omega

theorem two_mul_F_le {x : ℤ} (hx : 0 ≤ x) :
    2 * F x ≤ 3 ^ (if x % 2 = 1 then 1 else 0) * x := by
  rcases Int.emod_two_eq x with h | h
  · simp only [F, h, ite_true, show ¬ ((0 : ℤ) = 1) by norm_num, ite_false, pow_zero]; omega
  · simp only [F, h, show ¬ ((1 : ℤ) = 0) by norm_num, ite_true, ite_false, pow_one]; omega

theorem iterate_nonneg : ∀ (t : ℕ) {x : ℤ}, 0 ≤ x → 0 ≤ F^[t] x
  | 0, _, hx => hx
  | t + 1, _, hx => by
    rw [Function.iterate_succ_apply]; exact iterate_nonneg t (F_nonneg hx)

/-- `2^t F^t(x) ≤ 3^h x` for `x ≥ 0`. -/
theorem pow_mul_iterate_le : ∀ (t : ℕ) (x : ℤ), 0 ≤ x →
    2 ^ t * F^[t] x ≤ 3 ^ oddCount t x * x
  | 0, x, _ => by simp [oddCount]
  | t + 1, x, hx => by
    have ih := pow_mul_iterate_le t (F x) (F_nonneg hx)
    have h1 := two_mul_F_le hx
    rw [Function.iterate_succ_apply, oddCount_succ, pow_succ, pow_add]
    have h3 : (0 : ℤ) ≤ 3 ^ oddCount t (F x) := by positivity
    calc 2 ^ t * 2 * F^[t] (F x) = 2 * (2 ^ t * F^[t] (F x)) := by ring
      _ ≤ 2 * (3 ^ oddCount t (F x) * F x) := by linarith
      _ = 3 ^ oddCount t (F x) * (2 * F x) := by ring
      _ ≤ 3 ^ oddCount t (F x) * (3 ^ (if x % 2 = 1 then 1 else 0) * x) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ = _ := by ring

/-- Shell inputs `0 ≤ u < 6·2^t` with at most `j` odd steps land below `6·3^j`. -/
theorem iterate_lt_of_shell {t j : ℕ} {u : ℤ} (h0 : 0 ≤ u) (hu : u < 6 * 2 ^ t)
    (hj : oddCount t u ≤ j) : F^[t] u < 6 * 3 ^ j := by
  have h1 := pow_mul_iterate_le t u h0
  have h2 : (3 : ℤ) ^ oddCount t u ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h3 : (0 : ℤ) < 2 ^ t := by positivity
  have h4 : 2 ^ t * F^[t] u < 2 ^ t * (6 * 3 ^ j) := by
    calc 2 ^ t * F^[t] u ≤ 3 ^ oddCount t u * u := h1
      _ ≤ 3 ^ j * u := mul_le_mul_of_nonneg_right h2 h0
      _ < 3 ^ j * (6 * 2 ^ t) := mul_lt_mul_of_pos_left hu (by positivity)
      _ = 2 ^ t * (6 * 3 ^ j) := by ring
  exact lt_of_mul_lt_mul_left h4 h3.le

end CollatzConjecture.NegativeParityWord
