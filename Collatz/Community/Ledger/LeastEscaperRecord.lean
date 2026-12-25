import Mathlib
import Collatz.Community.Ledger.LeastEscaperPrefix

/-!
# Two-sided record inequality and the least escaper's prefix up to `3^J ≤ a`

`T = shortcutStep`, `J = oddCount t x`. For all `t`, `x`:
`2·2^t·T^t x + 2^t ≤ 3^J (2x + 2^t)` (i.e. `2^t T^t x - 3^J x ≤ (3^J - 1) 2^t / 2`).
For a least positive start `a` outside a `T`-invariant property, `T^t a ≥ a` for all `t`, hence
`2^t < 2·3^(oddCount t a)` whenever `3^(oddCount t a) ≤ a`: the odd share stays above `log₃ 2`
(up to one step) for the whole prefix along which `3^J ≤ a`, about `log₂ a` steps.
-/

namespace CollatzConjecture.LeastEscaperRecord

open Function CollatzConjecture.SignedPrefixGate

theorem upper : ∀ (t x : ℕ),
    2 * 2 ^ t * shortcutStep^[t] x + 2 ^ t ≤ 3 ^ (oddCount t x) * (2 * x + 2 ^ t)
  | 0, x => by simp [oddCount]
  | t + 1, x => by
    have ih := upper t (shortcutStep x)
    have hA1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [iterate_succ_apply, CylinderBlockMoments.oc_succ, pow_succ 2 t, pow_add]
    generalize shortcutStep^[t] (shortcutStep x) = Z at ih ⊢
    generalize 3 ^ (oddCount t (shortcutStep x)) = G at ih ⊢
    generalize 2 ^ t = A at ih hA1 ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [TenHalvingMerger.step_of_even h] at ih
      rw [h, pow_zero, mul_one]
      have hx : x = 2 * (x / 2) := by omega
      rw [hx]
      generalize x / 2 = y at ih ⊢
      linarith
    · rw [TenHalvingMerger.step_of_odd h] at ih
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      rw [e] at ih
      rw [h, pow_one]
      have hGA : G ≤ G * A := Nat.le_mul_of_pos_right G hA1
      linarith

/-- A least escaper never goes below itself. -/
theorem least_ge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a : ℕ}
    (ha : 0 < a) (hna : ¬ P a) (hmin : ∀ y, 0 < y → y < a → P y) (t : ℕ) :
    a ≤ shortcutStep^[t] a := by
  by_contra h
  exact hna ((LeastEscaperPrefix.inv_iter inv t a).mpr
    (hmin _ (LeastEscaperPrefix.iter_pos t ha) (not_le.mp h)))

/-- **Least escaper, long prefix.** `2^t < 2·3^J` for every `t` with `3^J ≤ a`. -/
theorem least_prefix {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a : ℕ}
    (ha : 0 < a) (hna : ¬ P a) (hmin : ∀ y, 0 < y → y < a → P y) (t : ℕ)
    (hJ : 3 ^ (oddCount t a) ≤ a) : 2 ^ t < 2 * 3 ^ (oddCount t a) := by
  have U := upper t a
  have hge := least_ge inv ha hna hmin t
  have hA1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  generalize shortcutStep^[t] a = Z at U hge
  generalize 3 ^ (oddCount t a) = G at U hJ ⊢
  generalize 2 ^ t = A at U hA1 ⊢
  have h1 : 2 * A * a ≤ 2 * A * Z := Nat.mul_le_mul_left (2 * A) hge
  have h2 : G * A ≤ a * A := Nat.mul_le_mul_right A hJ
  have h3 : A * a < 2 * G * a := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h3

end CollatzConjecture.LeastEscaperRecord
