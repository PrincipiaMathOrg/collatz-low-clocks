import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs

/-!
# Tail weight of an inverse word

A word is a list of booleans, `false` for an even reverse step `E` and `true` for an odd reverse
step `O`.  Its weight is the rational accumulated by reading the word from the left with
`E : t ↦ (1 + t) / 2` and `O : t ↦ 3 t / 2`.

* `weight_append`: the weight of `p ++ w` is the weight of `p` plus `3 ^ odds p / 2 ^ p.length`
  times the weight of `w`.
* `weight_append_bounds`: if `p ++ w` has at most `K` odd steps, the weight of `p ++ w` lies between
  the weight of `p` and that weight plus `3 ^ K / 2 ^ (p.length + K - odds p)`, whatever `w` is.

The second statement is the infinite-continuation step: a prefix fixes the weight of every extension
up to an explicit error that no longer depends on the extension.
-/

namespace CollatzConjecture.HeightOneInverseWordTail

/-- The number of odd steps (`true` entries) of a word. -/
def odds (w : List Bool) : ℕ := w.count true

/-- The weight of a word: `E` sends `t` to `(1 + t) / 2`, `O` sends `t` to `3 t / 2`. -/
def weight : List Bool → ℚ
  | [] => 0
  | false :: w => (1 + weight w) / 2
  | true :: w => 3 * weight w / 2

@[simp] theorem odds_nil : odds [] = 0 := rfl
@[simp] theorem odds_cons_false (w : List Bool) : odds (false :: w) = odds w := by simp [odds]
@[simp] theorem odds_cons_true (w : List Bool) : odds (true :: w) = odds w + 1 := by simp [odds]
theorem odds_append (p w : List Bool) : odds (p ++ w) = odds p + odds w := by simp [odds]
theorem odds_le_length (w : List Bool) : odds w ≤ w.length := List.count_le_length

@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons_false (w : List Bool) : weight (false :: w) = (1 + weight w) / 2 := rfl
@[simp] theorem weight_cons_true (w : List Bool) : weight (true :: w) = 3 * weight w / 2 := rfl

/-- Theorem (1): the weight of a concatenation. -/
theorem weight_append (p w : List Bool) :
    weight (p ++ w) = weight p + (3 : ℚ) ^ odds p / 2 ^ p.length * weight w := by
  induction p with
  | nil => simp
  | cons b p ih =>
    cases b
    · simp only [List.cons_append, weight_cons_false, ih, odds_cons_false, List.length_cons, pow_succ]
      field_simp
      ring
    · simp only [List.cons_append, weight_cons_true, ih, odds_cons_true, List.length_cons, pow_succ]
      field_simp

theorem weight_nonneg (w : List Bool) : 0 ≤ weight w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [weight_cons_false]; positivity
    · rw [weight_cons_true]; positivity

/-- A word with `k` odd steps has weight at most `(3/2) ^ k`. -/
theorem weight_le (w : List Bool) : weight w ≤ ((3 : ℚ) / 2) ^ odds w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [weight_cons_false, odds_cons_false]
      have one : (1 : ℚ) ≤ ((3 : ℚ) / 2) ^ odds w := one_le_pow₀ (by norm_num)
      linarith
    · rw [weight_cons_true, odds_cons_true, pow_succ]
      linarith

/-- Theorem (2): a prefix determines the weight of every extension with at most `K` odd steps,
up to `3 ^ K / 2 ^ (p.length + K - odds p)`. -/
theorem weight_append_bounds (p w : List Bool) (K : ℕ) (few : odds (p ++ w) ≤ K) :
    weight p ≤ weight (p ++ w) ∧
      weight (p ++ w) ≤ weight p + (3 : ℚ) ^ K / 2 ^ (p.length + K - odds p) := by
  rw [weight_append]
  have nonneg := weight_nonneg w
  have upper := weight_le w
  have short := odds_le_length p
  rw [odds_append] at few
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le few
  have exponent : p.length + (odds p + odds w + j) - odds p = p.length + odds w + j := by omega
  have scale : (0 : ℚ) ≤ (3 : ℚ) ^ odds p / 2 ^ p.length := by positivity
  refine ⟨le_add_of_nonneg_right (mul_nonneg scale nonneg), ?_⟩
  have step : (3 : ℚ) ^ odds p / 2 ^ p.length * weight w ≤
      (3 : ℚ) ^ odds p / 2 ^ p.length * ((3 : ℚ) / 2) ^ odds w :=
    mul_le_mul_of_nonneg_left upper scale
  have grow : (1 : ℚ) ≤ ((3 : ℚ) / 2) ^ j := one_le_pow₀ (by norm_num)
  have base : (0 : ℚ) ≤ (3 : ℚ) ^ odds p / 2 ^ p.length * ((3 : ℚ) / 2) ^ odds w := by positivity
  have last : (3 : ℚ) ^ (odds p + odds w + j) / 2 ^ (p.length + odds w + j) =
      (3 : ℚ) ^ odds p / 2 ^ p.length * ((3 : ℚ) / 2) ^ odds w * ((3 : ℚ) / 2) ^ j := by
    rw [div_pow, div_pow, pow_add, pow_add, pow_add, pow_add]
    field_simp
  rw [exponent, last]
  nlinarith [mul_le_mul_of_nonneg_left grow base]

/-- Endpoint controls. -/
example : weight [false, true, false] = 7 / 8 := by norm_num [weight]
example : weight [true, false, false] = 9 / 8 := by norm_num [weight]

#print axioms weight_append
#print axioms weight_append_bounds

end CollatzConjecture.HeightOneInverseWordTail
