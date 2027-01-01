import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.GeneralizedStepCycles

/-! # Sharp bounds for the numerator of a parity word

`GeneralizedStepCycles` writes `k` steps of the `3x + d` map as
`2^k T^k x = 3^e x + d · num w`, where `w` is the parity word of `x` and `e` its number of odd
letters. This file bounds `num w` in terms of `k` and `e` only, and shows the bounds are attained.

* `three_pow_le_num_add`: `3^e - 2^e ≤ num w`, with equality when all odd letters come first
  (`num_replicate_true_append_false`);
* `two_pow_mul_num_add_le`: `2^e (num w + 2^k) ≤ 3^e 2^k`, that is `num w ≤ 2^(k-e) (3^e - 2^e)`,
  with equality when all odd letters come last (`num_replicate_false_append_true`);
* `num_add_two_pow_le`: `num w + 2^k ≤ 3^k`.

Consequences for the iterates (`0 ≤ d` odd):

* `iterate_lower`: `3^e (x + d) ≤ 2^k T^k x + 2^e d`;
* `iterate_upper`: `2^e 2^k (T^k x + d) ≤ 3^e (2^e x + 2^k d)`.

For the shortcut map on `ℕ` (`ones_word_natCast` identifies `e` with `shortcutOddCount k n`)
these read `3^e (n + 1) ≤ 2^k T^k n + 2^e` and `2^e 2^k (T^k n + 1) ≤ 3^e (2^e n + 2^k)`
(`shortcut_lower`, `shortcut_upper`). They sharpen the two bounds of
`shortcutIterate_add_one_bounds`, which have `2^k` in place of `2^e` on the left and `3^k` in
place of `3^e 2^(k-e)` on the right.

Consequences for periodic points of `3x + 1` on `ℤ` with period `k ≥ 1`:

* `abs_le_of_iterate_eq`: `|x| ≤ 3^k - 2^k`, so there are finitely many for each `k`;
* `three_pow_lt_two_pow_of_pos`, `two_pow_lt_three_pow_of_neg`: `3^e < 2^k` for a positive
  periodic point and `2^k < 3^e` for a negative one;
* `cycle_equation_bounds`: `3^e - 2^e ≤ (2^k - 3^e) x ≤ 2^(k-e) (3^e - 2^e)`.

These bounds use only the number of odd steps. They do not exclude any cycle of the shortcut
map. -/

namespace CollatzConjecture.ParityWordBounds

open CollatzConjecture CollatzConjecture.GeneralizedStepCycles

/-! ## Counting odd letters -/

theorem ones_cons_true (t : List Bool) : ones (true :: t) = ones t + 1 := by
  first | rfl | simp [ones]

theorem ones_cons_false (t : List Bool) : ones (false :: t) = ones t := by
  first | rfl | simp [ones]

theorem ones_le_length (w : List Bool) : ones w ≤ w.length := by
  induction w with
  | nil => simp [ones]
  | cons b t ih =>
    cases b
    · rw [ones_cons_false, List.length_cons]
      omega
    · rw [ones_cons_true, List.length_cons]
      omega

theorem ones_replicate_true (e : ℕ) : ones (List.replicate e true) = e := by
  induction e with
  | zero => simp [ones]
  | succ e ih => rw [List.replicate_succ, ones_cons_true, ih]

theorem ones_replicate_false (m : ℕ) : ones (List.replicate m false) = 0 := by
  induction m with
  | zero => simp [ones]
  | succ m ih => rw [List.replicate_succ, ones_cons_false, ih]

/-! ## Bounds for the numerator -/

theorem num_nonneg (w : List Bool) : 0 ≤ num w := by
  induction w with
  | nil => simp [num]
  | cons b t ih =>
    cases b
    · rw [num_cons_false]
      linarith
    · rw [num_cons_true]
      have h : (0 : ℤ) < 3 ^ ones t := by positivity
      linarith

/-- Lower bound: `3^e - 2^e ≤ num w` for a word with `e` odd letters. -/
theorem three_pow_le_num_add (w : List Bool) : (3 : ℤ) ^ ones w ≤ num w + 2 ^ ones w := by
  induction w with
  | nil => simp [ones, num]
  | cons b t ih =>
    have h0 := num_nonneg t
    cases b
    · rw [ones_cons_false, num_cons_false]
      linarith
    · rw [ones_cons_true, num_cons_true, pow_succ (3 : ℤ) (ones t), pow_succ (2 : ℤ) (ones t)]
      linarith

theorem two_pow_ones_le (t : List Bool) : (2 : ℤ) ^ ones t ≤ 2 ^ t.length := by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) (ones_le_length t)

theorem three_pow_ones_le (t : List Bool) : (3 : ℤ) ^ ones t ≤ 3 ^ t.length := by
  exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 3) (ones_le_length t)

/-- Upper bound: `num w ≤ 2^(k-e) (3^e - 2^e)` for a word of length `k` with `e` odd letters,
written without subtraction. -/
theorem two_pow_mul_num_add_le (w : List Bool) :
    (2 : ℤ) ^ ones w * (num w + 2 ^ w.length) ≤ 3 ^ ones w * 2 ^ w.length := by
  induction w with
  | nil => simp [ones, num]
  | cons b t ih =>
    cases b
    · rw [ones_cons_false, num_cons_false, List.length_cons, pow_succ (2 : ℤ) t.length]
      first | linarith | nlinarith [ih]
    · have hm : (2 : ℤ) ^ ones t * 3 ^ ones t ≤ 2 ^ t.length * 3 ^ ones t :=
        mul_le_mul_of_nonneg_right (two_pow_ones_le t) (by positivity)
      rw [ones_cons_true, num_cons_true, List.length_cons, pow_succ (2 : ℤ) t.length,
        pow_succ (2 : ℤ) (ones t), pow_succ (3 : ℤ) (ones t)]
      first | linarith | nlinarith [ih, hm]

/-- The bound in terms of the length only: `num w + 2^k ≤ 3^k`. -/
theorem num_add_two_pow_le (w : List Bool) : num w + 2 ^ w.length ≤ 3 ^ w.length := by
  induction w with
  | nil => simp [num]
  | cons b t ih =>
    have hle := three_pow_ones_le t
    have h3 : (0 : ℤ) < 3 ^ t.length := by positivity
    cases b
    · rw [num_cons_false, List.length_cons, pow_succ (2 : ℤ) t.length,
        pow_succ (3 : ℤ) t.length]
      linarith
    · rw [num_cons_true, List.length_cons, pow_succ (2 : ℤ) t.length,
        pow_succ (3 : ℤ) t.length]
      linarith

/-! ## The bounds are attained -/

theorem num_replicate_true (e : ℕ) : num (List.replicate e true) = 3 ^ e - 2 ^ e := by
  induction e with
  | zero => simp [num]
  | succ e ih =>
    rw [List.replicate_succ, num_cons_true, ones_replicate_true, ih, pow_succ (3 : ℤ) e,
      pow_succ (2 : ℤ) e]
    ring

/-- Odd letters first: the lower bound `three_pow_le_num_add` is an equality. -/
theorem num_replicate_true_append_false (e m : ℕ) :
    num (List.replicate e true ++ List.replicate m false) = 3 ^ e - 2 ^ e := by
  induction m with
  | zero => simp [num_replicate_true]
  | succ m ih => rw [List.replicate_succ', ← List.append_assoc, num_append_false, ih]

theorem ones_replicate_true_append_false (e m : ℕ) :
    ones (List.replicate e true ++ List.replicate m false) = e := by
  simp [ones_append, ones_replicate_true, ones_replicate_false]

theorem num_replicate_false_append (m : ℕ) (w : List Bool) :
    num (List.replicate m false ++ w) = 2 ^ m * num w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, num_cons_false, ih, pow_succ (2 : ℤ) m]
    ring

/-- Odd letters last: the upper bound `two_pow_mul_num_add_le` is an equality,
`num w = 2^m (3^e - 2^e)` with `m = k - e`. -/
theorem num_replicate_false_append_true (m e : ℕ) :
    num (List.replicate m false ++ List.replicate e true) = 2 ^ m * (3 ^ e - 2 ^ e) := by
  rw [num_replicate_false_append, num_replicate_true]

theorem ones_replicate_false_append_true (m e : ℕ) :
    ones (List.replicate m false ++ List.replicate e true) = e := by
  simp [ones_append, ones_replicate_true, ones_replicate_false]

/-! ## Bounds for the iterates of `3x + d` -/

/-- `3^e (x + d) ≤ 2^k T^k x + 2^e d`, with `e` the number of odd steps among the first `k`. -/
theorem iterate_lower {d : ℤ} (hd : d % 2 = 1) (hd0 : 0 ≤ d) (k : ℕ) (x : ℤ) :
    3 ^ ones (word d k x) * (x + d) ≤
      2 ^ k * (stepZ d)^[k] x + 2 ^ ones (word d k x) * d := by
  have h := two_pow_mul_iterate d hd k x
  have h1 := mul_le_mul_of_nonneg_left (three_pow_le_num_add (word d k x)) hd0
  rw [mul_add] at h1
  first | linarith | nlinarith [h, h1]

/-- `2^e 2^k (T^k x + d) ≤ 3^e (2^e x + 2^k d)`, with `e` the number of odd steps among the first
`k`. -/
theorem iterate_upper {d : ℤ} (hd : d % 2 = 1) (hd0 : 0 ≤ d) (k : ℕ) (x : ℤ) :
    2 ^ ones (word d k x) * (2 ^ k * ((stepZ d)^[k] x + d)) ≤
      3 ^ ones (word d k x) * (2 ^ ones (word d k x) * x + 2 ^ k * d) := by
  have h := two_pow_mul_iterate d hd k x
  have h1 := mul_le_mul_of_nonneg_left (two_pow_mul_num_add_le (word d k x)) hd0
  rw [length_word] at h1
  have h2 : (2 : ℤ) ^ ones (word d k x) * (2 ^ k * (stepZ d)^[k] x) =
      2 ^ ones (word d k x) * (3 ^ ones (word d k x) * x + d * num (word d k x)) := by
    rw [h]
  first | linarith | nlinarith [h1, h2]

/-! ## The shortcut map on `ℕ` -/

theorem word_succ_of_even (d : ℤ) (k : ℕ) {x : ℤ} (hx : x % 2 = 0) :
    word d (k + 1) x = false :: word d k (stepZ d x) := by
  simp [word, hx]

theorem word_succ_of_odd (d : ℤ) (k : ℕ) {x : ℤ} (hx : x % 2 = 1) :
    word d (k + 1) x = true :: word d k (stepZ d x) := by
  simp [word, hx]

/-- On natural numbers the number of odd letters of the parity word is `shortcutOddCount`. -/
theorem ones_word_natCast (k : ℕ) :
    ∀ n : ℕ, ones (word 1 k (n : ℤ)) = shortcutOddCount k n := by
  induction k with
  | zero =>
    intro n
    first | rfl | simp [word, ones, shortcutOddCount]
  | succ k ih =>
    intro n
    rw [shortcutOddCount_succ_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [word_succ_of_even 1 k (x := (n : ℤ)) (by omega), ones_cons_false, stepZ_natCast, ih]
      omega
    · rw [word_succ_of_odd 1 k (x := (n : ℤ)) (by omega), ones_cons_true, stepZ_natCast, ih]
      omega

/-- The affine form of `k` shortcut steps with the parity-word numerator as offset. -/
theorem two_pow_mul_shortcutIterate (k n : ℕ) :
    (2 : ℤ) ^ k * (shortcutStep^[k] n : ℕ) =
      3 ^ shortcutOddCount k n * (n : ℤ) + num (word 1 k (n : ℤ)) := by
  have h := two_pow_mul_iterate 1 (by omega) k (n : ℤ)
  rw [iterate_stepZ_natCast, ones_word_natCast, one_mul] at h
  exact h

/-- Sharp lower bound: `3^e (n + 1) ≤ 2^k T^k n + 2^e` with `e = shortcutOddCount k n`. -/
theorem shortcut_lower (k n : ℕ) :
    3 ^ shortcutOddCount k n * (n + 1) ≤
      2 ^ k * shortcutStep^[k] n + 2 ^ shortcutOddCount k n := by
  have h := iterate_lower (d := 1) (by omega) (by omega) k (n : ℤ)
  rw [iterate_stepZ_natCast, ones_word_natCast, mul_one] at h
  exact_mod_cast h

/-- Sharp upper bound: `2^e 2^k (T^k n + 1) ≤ 3^e (2^e n + 2^k)` with
`e = shortcutOddCount k n`. -/
theorem shortcut_upper (k n : ℕ) :
    2 ^ shortcutOddCount k n * (2 ^ k * (shortcutStep^[k] n + 1)) ≤
      3 ^ shortcutOddCount k n * (2 ^ shortcutOddCount k n * n + 2 ^ k) := by
  have h := iterate_upper (d := 1) (by omega) (by omega) k (n : ℤ)
  rw [iterate_stepZ_natCast, ones_word_natCast, mul_one] at h
  exact_mod_cast h

/-! ## Periodic points of `3x + 1` on `ℤ` -/

theorem den_ne_zero {w : List Bool} (hw : w ≠ []) : den w ≠ 0 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b t =>
    have hd := den_cons_emod_two b t
    intro h0
    omega

theorem word_ne_nil {k : ℕ} (hk : 0 < k) (d x : ℤ) : word d k x ≠ [] := by
  intro hnil
  have h := length_word d k x
  rw [hnil, List.length_nil] at h
  omega

/-- The two-sided bound for a periodic point: `3^e - 2^e ≤ (2^k - 3^e) x` and
`2^e ((2^k - 3^e) x + 2^k) ≤ 3^e 2^k`. -/
theorem cycle_equation_bounds {k : ℕ} {x : ℤ} (h : (stepZ 1)^[k] x = x) :
    (3 : ℤ) ^ ones (word 1 k x) ≤
        (2 ^ k - 3 ^ ones (word 1 k x)) * x + 2 ^ ones (word 1 k x) ∧
      (2 : ℤ) ^ ones (word 1 k x) * ((2 ^ k - 3 ^ ones (word 1 k x)) * x + 2 ^ k) ≤
        3 ^ ones (word 1 k x) * 2 ^ k := by
  have h1 := (iterate_eq_iff k x).1 h
  unfold den at h1
  rw [length_word] at h1
  have ha := three_pow_le_num_add (word 1 k x)
  have hb := two_pow_mul_num_add_le (word 1 k x)
  rw [length_word] at hb
  rw [← h1] at ha hb
  exact ⟨ha, hb⟩

/-- A positive periodic point has `3^e < 2^k`. -/
theorem three_pow_lt_two_pow_of_pos {k : ℕ} (hk : 0 < k) {x : ℤ} (hx : 0 < x)
    (h : (stepZ 1)^[k] x = x) : (3 : ℤ) ^ ones (word 1 k x) < 2 ^ k := by
  have h1 := (iterate_eq_iff k x).1 h
  have h0 := num_nonneg (word 1 k x)
  have hne := den_ne_zero (word_ne_nil hk 1 x)
  have hpos : 0 < den (word 1 k x) := by
    rcases lt_or_gt_of_ne hne with hneg | hp
    · have := mul_neg_of_neg_of_pos hneg hx
      linarith
    · exact hp
  unfold den at hpos
  rw [length_word] at hpos
  linarith

/-- A negative periodic point has `2^k < 3^e`. -/
theorem two_pow_lt_three_pow_of_neg {k : ℕ} (hk : 0 < k) {x : ℤ} (hx : x < 0)
    (h : (stepZ 1)^[k] x = x) : (2 : ℤ) ^ k < 3 ^ ones (word 1 k x) := by
  have h1 := (iterate_eq_iff k x).1 h
  have h0 := num_nonneg (word 1 k x)
  have hne := den_ne_zero (word_ne_nil hk 1 x)
  have hneg : den (word 1 k x) < 0 := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact hn
    · have := mul_neg_of_pos_of_neg hp hx
      linarith
  unfold den at hneg
  rw [length_word] at hneg
  linarith

/-- A periodic point of `3x + 1` on `ℤ` with period `k ≥ 1` satisfies `|x| ≤ 3^k - 2^k`. -/
theorem abs_le_of_iterate_eq {k : ℕ} (hk : 0 < k) {x : ℤ} (h : (stepZ 1)^[k] x = x) :
    |x| ≤ 3 ^ k - 2 ^ k := by
  have h1 := (iterate_eq_iff k x).1 h
  have hb := num_add_two_pow_le (word 1 k x)
  rw [length_word] at hb
  have h0 := num_nonneg (word 1 k x)
  have hne := den_ne_zero (word_ne_nil hk 1 x)
  have habs : |den (word 1 k x)| * |x| = num (word 1 k x) := by
    rw [← abs_mul, h1, abs_of_nonneg h0]
  have h1le : 1 ≤ |den (word 1 k x)| := Int.one_le_abs hne
  have hx0 : 0 ≤ |x| := abs_nonneg x
  nlinarith [mul_nonneg (sub_nonneg.mpr h1le) hx0]

/-- For `k = 1` the bound is sharp: a fixed point has `|x| ≤ 1`, and `-1` is one
(`GeneralizedStepCycles.stepZ_neg_one`). -/
theorem abs_le_one_of_fixed {x : ℤ} (h : stepZ 1 x = x) : |x| ≤ 1 :=
  (abs_le_of_iterate_eq (k := 1) (by norm_num) (x := x) h).trans (by norm_num)

end CollatzConjecture.ParityWordBounds
