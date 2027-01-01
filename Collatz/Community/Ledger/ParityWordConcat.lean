import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.GeneralizedStepCycles
import Collatz.Community.Ledger.ParityWordBounds
import Collatz.Community.Ledger.ParityWordCongruence

/-! # Concatenation and repetition of parity words

Notation of `GeneralizedStepCycles`: `stepZ d` is the `3x + d` map on `ℤ`, `word d k x` the
parity word of the first `k` steps of `x`, and `ones w`, `num w`, `den w = 2^k - 3^e` the number
of odd letters, the numerator and the denominator of a word `w`.

Composition of orbit segments is concatenation of words:

* `word_add`: `word d (j + k) x = word d j x ++ word d k (T^j x)`;
* `num_append`: `num (u ++ v) = 3^(ones v) · num u + 2^|u| · num v`, the composition law of the
  affine maps `x ↦ (3^e x + d · num w) / 2^k`;
* `den_append`: `den (u ++ v) = 2^|u| · den v + 3^(ones v) · den u`;
* `num_word_add`, `num_word_natCast_add`: the resulting cocycle identity along an orbit.

Cycle points:

* `word_num`: the point `num w` of the cycle of `3x + den w` has parity word `w`;
* `num_injective`: words with the same length and the same number of odd letters have
  different numerators.

Repetition (`rep w m` is `w` written `m` times):

* `den_mul_num_rep`: `den w · num (w^m) = num w · den (w^m)`, so `w` and `w^m` give the same
  rational number `num / den`;
* `word_mul_of_iterate`: a point of period `k` has the parity word `(word d k x)^m` over `m k`
  steps;
* `iterate_eq_of_word_rep`: conversely, an integer whose parity word over `m |w|` steps is `w^m`
  for every `m` is a periodic point (`d` odd, `w` nonempty);
* `iterate_eq_iff_word_rep`: a point is periodic with period `k` exactly when its parity sequence
  is periodic with period `k`.

Transpositions and rotations:

* `num_swap`, `num_swap_lt`: moving an odd letter one place towards the front lowers the
  numerator by `2^|u| · 3^(ones v)`;
* `num_rotate`: `2^|u| · num (v ++ u) = 3^(ones u) · num (u ++ v) + den (u ++ v) · num u`, the
  algebraic form of "the cycle points of the rotations of a word form one orbit".

The statements on repetition are the integer case of the fact that the `2`-adic integers with an
eventually periodic parity sequence are rational; for natural numbers and `d = 1` see
`ParityPeriodicOrbits`. Nothing here bounds or excludes cycles. -/

namespace CollatzConjecture.ParityWordConcat

open CollatzConjecture CollatzConjecture.GeneralizedStepCycles

/-! ## Concatenation -/

/-- The numerator of a concatenation: the composition law of the affine maps of two orbit
segments. -/
theorem num_append (u v : List Bool) :
    num (u ++ v) = 3 ^ ones v * num u + 2 ^ u.length * num v := by
  induction u with
  | nil => simp [num]
  | cons b u ih =>
    cases b
    · rw [List.cons_append, num_cons_false, num_cons_false, ih, List.length_cons]
      ring
    · rw [List.cons_append, num_cons_true, num_cons_true, ih, ones_append, List.length_cons]
      ring

/-- The denominator of a concatenation. -/
theorem den_append (u v : List Bool) :
    den (u ++ v) = 2 ^ u.length * den v + 3 ^ ones v * den u := by
  unfold den
  rw [List.length_append, ones_append]
  ring

/-- The parity word of `j + k` steps is the word of the first `j` steps followed by the word of
the next `k` steps. -/
theorem word_add (d : ℤ) (j k : ℕ) : ∀ x : ℤ,
    word d (j + k) x = word d j x ++ word d k ((stepZ d)^[j] x) := by
  induction j with
  | zero =>
    intro x
    show word d (0 + k) x = word d k x
    rw [Nat.zero_add]
  | succ j ih =>
    intro x
    have h := ih (stepZ d x)
    have e : j + 1 + k = (j + k) + 1 := by omega
    rw [e]
    show decide (x % 2 = 1) :: word d (j + k) (stepZ d x) =
      decide (x % 2 = 1) :: (word d j (stepZ d x) ++ word d k ((stepZ d)^[j] (stepZ d x)))
    rw [h]

theorem ones_word_add (d : ℤ) (j k : ℕ) (x : ℤ) :
    ones (word d (j + k) x) = ones (word d j x) + ones (word d k ((stepZ d)^[j] x)) := by
  rw [word_add d j k x, ones_append]

/-- The cocycle identity for the numerators along an orbit. -/
theorem num_word_add (d : ℤ) (j k : ℕ) (x : ℤ) :
    num (word d (j + k) x) =
      3 ^ ones (word d k ((stepZ d)^[j] x)) * num (word d j x) +
        2 ^ j * num (word d k ((stepZ d)^[j] x)) := by
  rw [word_add d j k x, num_append, length_word d j x]

/-- The cocycle identity for the shortcut map on `ℕ`. -/
theorem num_word_natCast_add (j k n : ℕ) :
    num (word 1 (j + k) (n : ℤ)) =
      3 ^ shortcutOddCount k (shortcutStep^[j] n) * num (word 1 j (n : ℤ)) +
        2 ^ j * num (word 1 k ((shortcutStep^[j] n : ℕ) : ℤ)) := by
  rw [num_word_add 1 j k (n : ℤ), iterate_stepZ_natCast j n,
    ParityWordBounds.ones_word_natCast k (shortcutStep^[j] n)]

/-! ## Cycle points -/

/-- The point `num w` of the cycle of `3x + den w` has parity word `w`. -/
theorem word_num {w : List Bool} (hw : w ≠ []) : word (den w) w.length (num w) = w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b t =>
    refine ParityWordCongruence.word_eq_of_dvd (den_cons_emod_two b t) (b :: t) (num (b :: t))
      ⟨num (b :: t), ?_⟩
    unfold den
    ring

/-- Words with the same length and the same number of odd letters have different numerators. -/
theorem num_injective {w w' : List Bool} (hl : w.length = w'.length) (ho : ones w = ones w')
    (h : num w = num w') : w = w' := by
  cases w with
  | nil =>
    cases w' with
    | nil => rfl
    | cons b t => simp at hl
  | cons b t =>
    have hw' : w' ≠ [] := by
      intro h0
      rw [h0] at hl
      simp at hl
    have hd : den (b :: t) = den w' := by
      unfold den
      rw [hl, ho]
    have h1 := word_num (w := b :: t) (List.cons_ne_nil b t)
    have h2 := word_num hw'
    rw [hd, hl, h] at h1
    exact h1.symm.trans h2

/-! ## Repetition -/

/-- The word `w` written `m` times. -/
def rep (w : List Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => w ++ rep w m

theorem length_rep (w : List Bool) (m : ℕ) : (rep w m).length = m * w.length := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    show (w ++ rep w m).length = (m + 1) * w.length
    rw [List.length_append, ih]
    ring

theorem ones_rep (w : List Bool) (m : ℕ) : ones (rep w m) = m * ones w := by
  induction m with
  | zero => simp [rep, ones]
  | succ m ih =>
    show ones (w ++ rep w m) = (m + 1) * ones w
    rw [ones_append, ih]
    ring

/-- `w` and `w^m` give the same rational number `num / den`. -/
theorem den_mul_num_rep (w : List Bool) (m : ℕ) :
    den w * num (rep w m) = num w * den (rep w m) := by
  induction m with
  | zero => simp [rep, num, den, ones]
  | succ m ih =>
    show den w * num (w ++ rep w m) = num w * den (w ++ rep w m)
    rw [num_append, den_append]
    linear_combination (2 : ℤ) ^ w.length * ih

/-- A point of period `k` has the parity word `(word d k x)^m` over `m k` steps. -/
theorem word_mul_of_iterate {d : ℤ} {k : ℕ} {x : ℤ} (h : (stepZ d)^[k] x = x) (m : ℕ) :
    word d (m * k) x = rep (word d k x) m := by
  induction m with
  | zero =>
    have h0 : word d (0 * k) x = word d 0 x := by rw [Nat.zero_mul]
    exact h0
  | succ m ih =>
    have e : (m + 1) * k = k + m * k := by ring
    show word d ((m + 1) * k) x = word d k x ++ rep (word d k x) m
    rw [e, word_add d k (m * k) x, h, ih]

/-- An integer whose parity word over `m |w|` steps is `w^m` for every `m` is a periodic point
of `3x + d`. -/
theorem iterate_eq_of_word_rep {d : ℤ} (hd : d % 2 = 1) {w : List Bool} (hw : w ≠ []) {y : ℤ}
    (h : ∀ m, word d (m * w.length) y = rep w m) : (stepZ d)^[w.length] y = y := by
  have hk : 0 < w.length := by
    cases w with
    | nil => exact absurd rfl hw
    | cons b t => simp
  obtain ⟨c, hcdef⟩ : ∃ c : ℤ, c = den w * y - d * num w := ⟨_, rfl⟩
  have hdvd : ∀ m, (2 : ℤ) ^ (m * w.length) ∣ c := by
    intro m
    have h1 := two_pow_mul_iterate d hd (m * w.length) y
    rw [h m, ones_rep] at h1
    have h2 := den_mul_num_rep w m
    have h3 : den (rep w m) = 2 ^ (m * w.length) - 3 ^ (m * ones w) := by
      unfold den
      rw [length_rep, ones_rep]
    rw [h3] at h2
    have h4 : (2 : ℤ) ^ (m * w.length) ∣ 3 ^ (m * ones w) * c :=
      ⟨den w * (stepZ d)^[m * w.length] y - d * num w, by
        rw [hcdef]
        linear_combination (-den w) * h1 - d * h2⟩
    exact (ParityWordCongruence.isCoprime_two_pow_three_pow _ _).dvd_of_dvd_mul_left h4
  have hc : c = 0 := by
    by_contra hne
    have hm := hdvd (c.natAbs + 1)
    have h5 : c.natAbs + 1 < 2 ^ (c.natAbs + 1) := by
      first
        | exact Nat.lt_two_pow_self
        | exact Nat.lt_two_pow_self _
        | exact Nat.lt_pow_self (by norm_num)
    have h6 : 2 ^ (c.natAbs + 1) ≤ 2 ^ ((c.natAbs + 1) * w.length) := by
      first
        | exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hk)
        | exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h7 : (c.natAbs : ℤ) < 2 ^ ((c.natAbs + 1) * w.length) := by
      exact_mod_cast (by omega : c.natAbs < 2 ^ ((c.natAbs + 1) * w.length))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h8 := Int.le_of_dvd (by omega : (0 : ℤ) < -c) (dvd_neg.2 hm)
      omega
    · have h8 := Int.le_of_dvd hgt hm
      omega
  have hfin : 3 ^ ones w * y + d * num w = 2 ^ w.length * y := by
    have h9 : den w * y - d * num w = 0 := by rw [← hcdef, hc]
    unfold den at h9
    linear_combination (-1 : ℤ) * h9
  exact (ParityWordCongruence.iterate_eq_of_eq hd w hfin).2

/-- **Periodic points are the points with a periodic parity sequence.** For odd `d` and
`k > 0`, `T^k y = y` exactly when the parity word of `y` over `m k` steps is the `m`-fold
repetition of its word over `k` steps, for every `m`. -/
theorem iterate_eq_iff_word_rep {d : ℤ} (hd : d % 2 = 1) {k : ℕ} (hk : 0 < k) (y : ℤ) :
    (stepZ d)^[k] y = y ↔ ∀ m, word d (m * k) y = rep (word d k y) m := by
  constructor
  · intro h m
    exact word_mul_of_iterate h m
  · intro h
    have h1 : ∀ m, word d (m * (word d k y).length) y = rep (word d k y) m := by
      intro m
      rw [length_word d k y]
      exact h m
    have h2 := iterate_eq_of_word_rep hd (ParityWordBounds.word_ne_nil hk d y) h1
    rw [length_word d k y] at h2
    exact h2

/-! ## Transpositions and rotations -/

/-- Moving an odd letter one place towards the front lowers the numerator by
`2^|u| · 3^(ones v)`. -/
theorem num_swap (u v : List Bool) :
    num (u ++ false :: true :: v) =
      num (u ++ true :: false :: v) + 2 ^ u.length * 3 ^ ones v := by
  simp only [num_append, num_cons_false, num_cons_true, ParityWordBounds.ones_cons_false,
    ParityWordBounds.ones_cons_true] <;> ring

theorem num_swap_lt (u v : List Bool) :
    num (u ++ true :: false :: v) < num (u ++ false :: true :: v) := by
  have h : (0 : ℤ) < 2 ^ u.length * 3 ^ ones v := by positivity
  have e := num_swap u v
  linarith

/-- The numerators of the rotations `u ++ v` and `v ++ u`. -/
theorem num_rotate (u v : List Bool) :
    2 ^ u.length * num (v ++ u) = 3 ^ ones u * num (u ++ v) + den (u ++ v) * num u := by
  rw [num_append, num_append]
  unfold den
  rw [List.length_append, ones_append]
  ring

end CollatzConjecture.ParityWordConcat
