import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.GeneralizedStepCycles
import Collatz.Community.Ledger.ParityWordBounds
import Collatz.Community.Ledger.EscapingStart

/-! # An orbit and the cycle points of its parity prefixes

`T = shortcutStep`. For a start `n` and a time `k` let `w = word 1 k n` be the parity word of
the first `k` steps, `e = shortcutOddCount k n` its number of odd letters, and
`num w`, `den w = 2^k - 3^e` its numerator and denominator (`GeneralizedStepCycles`). The
rational number `num w / den w` is the fixed point of the affine map `x ↦ (3^e x + num w) / 2^k`
that the first `k` steps apply to `n`.

* `two_pow_mul_iterate_sub`: `2^k (T^k n - n) = num w - den w · n`;
* `lt_iterate_iff`, `iterate_lt_iff`, `iterate_eq_iff`: `T^k n` is above, below or equal to `n`
  exactly when `den w · n` is below, above or equal to `num w`;
* `two_pow_mul_den_mul_iterate_sub`:
  `2^k (den w · T^k n - num w) = 3^e (den w · n - num w)`, the distance to the fixed point is
  multiplied by `3^e / 2^k`;
* `den_mul_iterate_lt_iff`, `lt_den_mul_iterate_iff`: `T^k n` and `n` are on the same side of
  the fixed point;
* `exists_iterate_lt_iff`: `n` has a finite stopping time iff `num w < den w · n` for some
  prefix `w`;
* `escaping_iff_words`: `n` is an escaping start (`EscapingStart.Escaping`) iff `n > 0` and
  `den w · n < num w` for every nonempty prefix `w` of its parity sequence.

These are exact reformulations in terms of the parity prefixes of `n` itself; the thresholds
of `CoefficientStoppingTime` are the bounds obtained from the extreme values of `num w` for
given `k` and `e`. Nothing here excludes an escaping start. -/

namespace CollatzConjecture.PrefixCyclePoint

open CollatzConjecture CollatzConjecture.GeneralizedStepCycles

/-- For `a > 0`, the factor `b` and the product `a b` have the same sign. -/
theorem sign_of_mul {a b c : ℤ} (ha : 0 < a) (h : a * b = c) :
    (0 < b ↔ 0 < c) ∧ (b < 0 ↔ c < 0) ∧ (b = 0 ↔ c = 0) := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hc : c < 0 := by
      rw [← h]
      exact mul_neg_of_pos_of_neg ha hb
    exact ⟨by constructor <;> intro <;> omega, by constructor <;> intro <;> omega,
      by constructor <;> intro <;> omega⟩
  · have hc : c = 0 := by rw [← h, hb, mul_zero]
    exact ⟨by constructor <;> intro <;> omega, by constructor <;> intro <;> omega,
      by constructor <;> intro <;> omega⟩
  · have hc : 0 < c := by
      rw [← h]
      exact mul_pos ha hb
    exact ⟨by constructor <;> intro <;> omega, by constructor <;> intro <;> omega,
      by constructor <;> intro <;> omega⟩

/-- The denominator of the parity word of the first `k` steps of `n`. -/
theorem den_word_natCast (k n : ℕ) :
    den (word 1 k (n : ℤ)) = 2 ^ k - 3 ^ shortcutOddCount k n := by
  unfold den
  rw [length_word 1 k (n : ℤ), ParityWordBounds.ones_word_natCast k n]

/-- `2^k (T^k n - n) = num w - den w · n` for the parity word `w` of the first `k` steps. -/
theorem two_pow_mul_iterate_sub (k n : ℕ) :
    (2 : ℤ) ^ k * (((shortcutStep^[k] n : ℕ) : ℤ) - (n : ℤ)) =
      num (word 1 k (n : ℤ)) - den (word 1 k (n : ℤ)) * (n : ℤ) := by
  have h := ParityWordBounds.two_pow_mul_shortcutIterate k n
  rw [den_word_natCast k n]
  linear_combination h

/-- The distance to the fixed point of the prefix is multiplied by `3^e / 2^k`. -/
theorem two_pow_mul_den_mul_iterate_sub (k n : ℕ) :
    (2 : ℤ) ^ k * (den (word 1 k (n : ℤ)) * ((shortcutStep^[k] n : ℕ) : ℤ) -
        num (word 1 k (n : ℤ))) =
      3 ^ shortcutOddCount k n * (den (word 1 k (n : ℤ)) * (n : ℤ) - num (word 1 k (n : ℤ))) := by
  have h := ParityWordBounds.two_pow_mul_shortcutIterate k n
  rw [den_word_natCast k n]
  linear_combination ((2 : ℤ) ^ k - 3 ^ shortcutOddCount k n) * h

theorem lt_iterate_iff (k n : ℕ) :
    n < shortcutStep^[k] n ↔ den (word 1 k (n : ℤ)) * (n : ℤ) < num (word 1 k (n : ℤ)) := by
  have h := (sign_of_mul (by positivity : (0 : ℤ) < 2 ^ k) (two_pow_mul_iterate_sub k n)).1
  constructor
  · intro hlt
    have h1 : (0 : ℤ) < ((shortcutStep^[k] n : ℕ) : ℤ) - (n : ℤ) := by omega
    have h2 := h.1 h1
    omega
  · intro hlt
    have h1 : (0 : ℤ) < num (word 1 k (n : ℤ)) - den (word 1 k (n : ℤ)) * (n : ℤ) := by omega
    have h2 := h.2 h1
    omega

theorem iterate_lt_iff (k n : ℕ) :
    shortcutStep^[k] n < n ↔ num (word 1 k (n : ℤ)) < den (word 1 k (n : ℤ)) * (n : ℤ) := by
  have h := (sign_of_mul (by positivity : (0 : ℤ) < 2 ^ k) (two_pow_mul_iterate_sub k n)).2.1
  constructor
  · intro hlt
    have h1 : ((shortcutStep^[k] n : ℕ) : ℤ) - (n : ℤ) < 0 := by omega
    have h2 := h.1 h1
    omega
  · intro hlt
    have h1 : num (word 1 k (n : ℤ)) - den (word 1 k (n : ℤ)) * (n : ℤ) < 0 := by omega
    have h2 := h.2 h1
    omega

theorem iterate_eq_iff (k n : ℕ) :
    shortcutStep^[k] n = n ↔ den (word 1 k (n : ℤ)) * (n : ℤ) = num (word 1 k (n : ℤ)) := by
  have h := (sign_of_mul (by positivity : (0 : ℤ) < 2 ^ k) (two_pow_mul_iterate_sub k n)).2.2
  constructor
  · intro heq
    have h1 : ((shortcutStep^[k] n : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
    have h2 := h.1 h1
    omega
  · intro heq
    have h1 : num (word 1 k (n : ℤ)) - den (word 1 k (n : ℤ)) * (n : ℤ) = 0 := by omega
    have h2 := h.2 h1
    omega

/-- `T^k n` is below the fixed point of the prefix exactly when `n` is. -/
theorem den_mul_iterate_lt_iff (k n : ℕ) :
    den (word 1 k (n : ℤ)) * ((shortcutStep^[k] n : ℕ) : ℤ) < num (word 1 k (n : ℤ)) ↔
      den (word 1 k (n : ℤ)) * (n : ℤ) < num (word 1 k (n : ℤ)) := by
  have h := (sign_of_mul (by positivity : (0 : ℤ) < 2 ^ k)
    (two_pow_mul_den_mul_iterate_sub k n)).2.1
  have h' := (sign_of_mul (by positivity : (0 : ℤ) < 3 ^ shortcutOddCount k n) rfl
    (c := 3 ^ shortcutOddCount k n *
      (den (word 1 k (n : ℤ)) * (n : ℤ) - num (word 1 k (n : ℤ))))).2.1
  constructor
  · intro hlt
    have h1 := h'.2 (h.1 (by omega))
    omega
  · intro hlt
    have h1 := h.2 (h'.1 (by omega))
    omega

/-- `T^k n` is above the fixed point of the prefix exactly when `n` is. -/
theorem lt_den_mul_iterate_iff (k n : ℕ) :
    num (word 1 k (n : ℤ)) < den (word 1 k (n : ℤ)) * ((shortcutStep^[k] n : ℕ) : ℤ) ↔
      num (word 1 k (n : ℤ)) < den (word 1 k (n : ℤ)) * (n : ℤ) := by
  have h := (sign_of_mul (by positivity : (0 : ℤ) < 2 ^ k)
    (two_pow_mul_den_mul_iterate_sub k n)).1
  have h' := (sign_of_mul (by positivity : (0 : ℤ) < 3 ^ shortcutOddCount k n) rfl
    (c := 3 ^ shortcutOddCount k n *
      (den (word 1 k (n : ℤ)) * (n : ℤ) - num (word 1 k (n : ℤ))))).1
  constructor
  · intro hlt
    have h1 := h'.2 (h.1 (by omega))
    omega
  · intro hlt
    have h1 := h.2 (h'.1 (by omega))
    omega

/-- A finite stopping time in terms of the parity prefixes. -/
theorem exists_iterate_lt_iff (n : ℕ) :
    (∃ k, shortcutStep^[k] n < n) ↔
      ∃ k, num (word 1 k (n : ℤ)) < den (word 1 k (n : ℤ)) * (n : ℤ) :=
  ⟨fun ⟨k, hk⟩ => ⟨k, (iterate_lt_iff k n).1 hk⟩, fun ⟨k, hk⟩ => ⟨k, (iterate_lt_iff k n).2 hk⟩⟩

/-- An escaping start is a positive integer below the fixed point of each of its nonempty
parity prefixes (in the cross-multiplied form, which also covers `den w ≤ 0`). -/
theorem escaping_iff_words (n : ℕ) :
    EscapingStart.Escaping n ↔
      0 < n ∧ ∀ k, 0 < k → den (word 1 k (n : ℤ)) * (n : ℤ) < num (word 1 k (n : ℤ)) := by
  constructor
  · intro h
    exact ⟨h.pos, fun k hk => (lt_iterate_iff k n).1 (h.lt_iterate hk)⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun k hk => (lt_iterate_iff k n).2 (h k hk)⟩

end CollatzConjecture.PrefixCyclePoint
