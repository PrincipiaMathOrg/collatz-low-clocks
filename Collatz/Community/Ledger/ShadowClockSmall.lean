import Collatz.Community.Ledger.ShadowClockFArithmetic

/-!
# Shadow clock ⇒ `Small(c)` (part lean-53040a81716f)

With `odd` from `ShadowClockFArithmetic`, the shortcut orbit is exactly affine along its own
parity word: `2^τ · T^τ c = 3^(odd τ c) · c + R τ c` (`affine`), where the shadow residual `R`
satisfies `R 0 x = 0` and `R (j+1) x = 3^(odd j (T x)) · (x % 2) + 2 · R j (T x)`.

`small_of_shadow`: if the clock has halved, `2K·3^(odd τ c) ≤ 2^τ`, and `c` is past the
threshold, `2K·R τ c ≤ 2^τ·c`, then `Small(c)`: `K · T^τ c ≤ c`. This holds for every `K`;
the campaign uses `K = 196609`. The template/word-agreement inputs (`τ ≤ m + G + 4`, `G ≥ 77`)
and the bound on `R` by `o_τ` stay with the caller as hypotheses.
-/

namespace CollatzConjecture.ShadowClockSmall

open Function
open ShadowClockFArithmetic (odd)

/-- The shadow residual of the first `j` shortcut steps. -/
def R : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => 3 ^ odd j (shortcutStep x) * (x % 2) + 2 * R j (shortcutStep x)

theorem two_mul_step (x : ℕ) : 2 * shortcutStep x = 3 ^ (x % 2) * x + x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [shortcutStep, if_pos (Nat.even_iff.mpr h), h, pow_zero]; omega
  · rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega), h, pow_one]; omega

theorem affine (j : ℕ) : ∀ x, 2 ^ j * shortcutStep^[j] x = 3 ^ odd j x * x + R j x := by
  induction j with
  | zero => intro x; simp [odd, R]
  | succ j ih =>
      intro x
      rw [iterate_succ_apply, pow_succ, odd.eq_2, R.eq_2, pow_add]
      have ih' := ih (shortcutStep x)
      have st := two_mul_step x
      calc 2 ^ j * 2 * shortcutStep^[j] (shortcutStep x)
          = 2 * (2 ^ j * shortcutStep^[j] (shortcutStep x)) := by ring
        _ = 2 * (3 ^ odd j (shortcutStep x) * shortcutStep x + R j (shortcutStep x)) := by
            rw [ih']
        _ = 3 ^ odd j (shortcutStep x) * (2 * shortcutStep x) + 2 * R j (shortcutStep x) := by
            ring
        _ = 3 ^ odd j (shortcutStep x) * (3 ^ (x % 2) * x + x % 2) +
              2 * R j (shortcutStep x) := by rw [st]
        _ = 3 ^ (x % 2) * 3 ^ odd j (shortcutStep x) * x +
              (3 ^ odd j (shortcutStep x) * (x % 2) + 2 * R j (shortcutStep x)) := by ring

theorem small_of_shadow {K τ c : ℕ} (clock : 2 * K * 3 ^ odd τ c ≤ 2 ^ τ)
    (cash : 2 * K * R τ c ≤ 2 ^ τ * c) : K * shortcutStep^[τ] c ≤ c := by
  have a := affine τ c
  have h1 : 2 ^ τ * (2 * (K * shortcutStep^[τ] c)) = 2 * K * 3 ^ odd τ c * c + 2 * K * R τ c := by
    rw [show 2 ^ τ * (2 * (K * shortcutStep^[τ] c)) = 2 * K * (2 ^ τ * shortcutStep^[τ] c) by ring,
      a]
    ring
  have h2 : 2 * K * 3 ^ odd τ c * c ≤ 2 ^ τ * c := Nat.mul_le_mul_right c clock
  have h3 : 2 ^ τ * (2 * (K * shortcutStep^[τ] c)) ≤ 2 ^ τ * (2 * c) := by
    rw [h1]
    calc 2 * K * 3 ^ odd τ c * c + 2 * K * R τ c ≤ 2 ^ τ * c + 2 ^ τ * c := add_le_add h2 cash
      _ = 2 ^ τ * (2 * c) := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (pow_pos (by norm_num) τ)
  omega

end CollatzConjecture.ShadowClockSmall
