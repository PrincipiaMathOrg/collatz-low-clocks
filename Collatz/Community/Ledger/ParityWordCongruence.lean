import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.GeneralizedStepCycles
import Collatz.Community.Ledger.ParityWordBounds

/-! # The parity word is a congruence condition

For the `3x + d` map `T` on `ℤ` (`d` odd) and a parity word `w` with `k` letters, `e` of them odd
(`GeneralizedStepCycles`):

* `word_eq_iff`: the first `k` steps of `x` have parity word `w` exactly when
  `2^k ∣ 3^e x + d · num w`. This is the finite form of the formula of D. J. Bernstein,
  *A non-iterative 2-adic statement of the 3N+1 conjecture*, Proc. Amer. Math. Soc. 121 (1994),
  for the 2-adic integer with a given parity sequence;
* `word_eq_word_iff`: `x` and `y` have the same word of length `k` iff `x ≡ y (mod 2^k)`;
* `exists_word_eq`: every word is the word of some integer.

So the map from `ℤ / 2^k` to parity words of length `k` is a bijection for every odd `d`; for
`d = 1` on `ℕ` this is the parity-vector bijection of Terras and Everett
(`ParityVectorBijection`).

* `three_pow_dvd`: `3^e ∣ 2^k T^k x - d · num w`, so the word determines `2^k T^k x` modulo `3^e`.

The inverse tree: the `k`-step predecessors of `y` correspond to the words `w` of length `k`
with `3^e ∣ 2^k y - d · num w`, one predecessor `x = (2^k y - d · num w) / 3^e` for each.

* `iterate_eq_of_eq`: if `3^e x + d · num w = 2^k y`, then `x` has word `w` and `T^k x = y`;
* `exists_iterate_eq_iff`: `y` has a predecessor with word `w` iff `3^e ∣ 2^k y - d · num w`;
* `eq_of_word_eq_of_iterate_eq`: that predecessor is unique;
* `eq_of_periodic_of_dvd`: two points of period `k ≥ 1` that agree modulo `2^k` are equal (for
  `d = 1` on `ℕ` this is `PeriodicPointCount.eq_of_fixed_of_mod_eq`).

For the shortcut map on `ℕ`:

* `iterate_eq_one_iff`: `T^k n = 1` iff `3^e n + num w = 2^k` for the word `w` of `n`;
* `reachesOne_iff_exists_word`: `n` reaches `1` iff `3^e n + num w = 2^k` for some word `w` with
  `k` letters, `e` of them odd.

The last statement is a restatement of the conjecture as a representation problem; it does not
make it easier. -/

namespace CollatzConjecture.ParityWordCongruence

open CollatzConjecture CollatzConjecture.GeneralizedStepCycles

/-- If `3^e y` is even, then `y` is even. -/
theorem emod_two_of_three_pow_mul {e : ℕ} {y m : ℤ} (h : 3 ^ e * y = 2 * m) : y % 2 = 0 := by
  have h3 := three_pow_emod_two e
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (3 : ℤ) ^ e = 2 * b + 1 := ⟨3 ^ e / 2, by omega⟩
  by_contra hy
  obtain ⟨a, ha⟩ : ∃ a : ℤ, y = 2 * a + 1 := ⟨y / 2, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (1 : ℤ) = 2 * z :=
    ⟨m - 2 * a * b - a - b, by linear_combination h - y * hb - (2 * b + 1) * ha⟩
  omega

/-- The word of `x` satisfies its congruence. -/
theorem dvd_of_word (d : ℤ) (hd : d % 2 = 1) (k : ℕ) (x : ℤ) :
    (2 : ℤ) ^ k ∣ 3 ^ ones (word d k x) * x + d * num (word d k x) :=
  ⟨(stepZ d)^[k] x, (two_pow_mul_iterate d hd k x).symm⟩

/-- The word determines `2^k T^k x` modulo `3^e`. -/
theorem three_pow_dvd (d : ℤ) (hd : d % 2 = 1) (k : ℕ) (x : ℤ) :
    (3 : ℤ) ^ ones (word d k x) ∣ 2 ^ k * (stepZ d)^[k] x - d * num (word d k x) :=
  ⟨x, by linear_combination two_pow_mul_iterate d hd k x⟩

/-- The congruence forces the word. -/
theorem word_eq_of_dvd {d : ℤ} (hd : d % 2 = 1) (w : List Bool) :
    ∀ x : ℤ, (2 : ℤ) ^ w.length ∣ 3 ^ ones w * x + d * num w → word d w.length x = w := by
  induction w with
  | nil =>
    intro x _
    first | rfl | simp [word]
  | cons b t ih =>
    intro x h
    rw [List.length_cons, pow_succ (2 : ℤ) t.length] at h
    obtain ⟨q, hq⟩ := h
    cases b
    · rw [ParityWordBounds.ones_cons_false, num_cons_false] at hq
      have hx : x % 2 = 0 :=
        emod_two_of_three_pow_mul (e := ones t) (m := 2 ^ t.length * q - d * num t)
          (by linear_combination hq)
      have e := two_mul_stepZ_of_even (d := d) hx
      have hdvd : (2 : ℤ) ^ t.length ∣ 3 ^ ones t * stepZ d x + d * num t := by
        refine ⟨q, ?_⟩
        have h2 : 2 * (3 ^ ones t * stepZ d x + d * num t) = 2 * (2 ^ t.length * q) := by
          linear_combination hq + 3 ^ ones t * e
        exact mul_left_cancel₀ (by norm_num) h2
      rw [List.length_cons, ParityWordBounds.word_succ_of_even d t.length hx, ih _ hdvd]
    · rw [ParityWordBounds.ones_cons_true, num_cons_true, pow_succ (3 : ℤ) (ones t)] at hq
      have hy : (3 * x + d) % 2 = 0 :=
        emod_two_of_three_pow_mul (e := ones t) (m := 2 ^ t.length * q - d * num t)
          (by linear_combination hq)
      have hx : x % 2 = 1 := by omega
      have e := two_mul_stepZ_of_odd hd hx
      have hdvd : (2 : ℤ) ^ t.length ∣ 3 ^ ones t * stepZ d x + d * num t := by
        refine ⟨q, ?_⟩
        have h2 : 2 * (3 ^ ones t * stepZ d x + d * num t) = 2 * (2 ^ t.length * q) := by
          linear_combination hq + 3 ^ ones t * e
        exact mul_left_cancel₀ (by norm_num) h2
      rw [List.length_cons, ParityWordBounds.word_succ_of_odd d t.length hx, ih _ hdvd]

/-- **The parity word as a congruence.** The first `k` steps of `x` under `3x + d` have parity
word `w` iff `2^k ∣ 3^e x + d · num w`. -/
theorem word_eq_iff {d : ℤ} (hd : d % 2 = 1) (w : List Bool) (x : ℤ) :
    word d w.length x = w ↔ (2 : ℤ) ^ w.length ∣ 3 ^ ones w * x + d * num w := by
  constructor
  · intro h
    have h1 := dvd_of_word d hd w.length x
    rw [h] at h1
    exact h1
  · exact word_eq_of_dvd hd w x

theorem isCoprime_two_pow_three_pow (k e : ℕ) : IsCoprime ((2 : ℤ) ^ k) ((3 : ℤ) ^ e) := by
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact h23.pow

/-- Two integers have the same parity word of length `k` iff they agree modulo `2^k`. -/
theorem word_eq_word_iff {d : ℤ} (hd : d % 2 = 1) (k : ℕ) (x y : ℤ) :
    word d k x = word d k y ↔ (2 : ℤ) ^ k ∣ x - y := by
  constructor
  · intro h
    have hx := dvd_of_word d hd k x
    have hy := dvd_of_word d hd k y
    rw [h] at hx
    have hsub : (2 : ℤ) ^ k ∣ 3 ^ ones (word d k y) * (x - y) := by
      have e : 3 ^ ones (word d k y) * (x - y) =
          (3 ^ ones (word d k y) * x + d * num (word d k y)) -
            (3 ^ ones (word d k y) * y + d * num (word d k y)) := by ring
      rw [e]
      exact dvd_sub hx hy
    have hco := isCoprime_two_pow_three_pow k (ones (word d k y))
    first
      | exact hco.dvd_of_dvd_mul_left hsub
      | exact hco.dvd_of_dvd_mul_right (by rwa [mul_comm] at hsub)
  · intro h
    have hy := dvd_of_word d hd k y
    have hx : (2 : ℤ) ^ k ∣ 3 ^ ones (word d k y) * x + d * num (word d k y) := by
      have e : 3 ^ ones (word d k y) * x + d * num (word d k y) =
          (3 ^ ones (word d k y) * y + d * num (word d k y)) +
            3 ^ ones (word d k y) * (x - y) := by ring
      rw [e]
      exact dvd_add hy (Dvd.dvd.mul_left h _)
    have hw := word_eq_of_dvd hd (word d k y) x (by rw [length_word]; exact hx)
    rw [length_word] at hw
    exact hw

/-- Every parity word is the word of some integer. -/
theorem exists_word_eq {d : ℤ} (hd : d % 2 = 1) (w : List Bool) :
    ∃ x : ℤ, word d w.length x = w := by
  obtain ⟨u, v, huv⟩ := isCoprime_two_pow_three_pow w.length (ones w)
  refine ⟨-(d * num w) * v, word_eq_of_dvd hd w _ ⟨(d * num w) * u, ?_⟩⟩
  linear_combination (-(d * num w)) * huv

/-! ## The shortcut map on `ℕ` -/

/-- `T^k n = 1` iff `3^e n + num w = 2^k` for the parity word `w` of the first `k` steps. -/
theorem iterate_eq_one_iff (k n : ℕ) :
    shortcutStep^[k] n = 1 ↔
      (3 : ℤ) ^ shortcutOddCount k n * (n : ℤ) + num (word 1 k (n : ℤ)) = 2 ^ k := by
  have h := ParityWordBounds.two_pow_mul_shortcutIterate k n
  constructor
  · intro h1
    rw [h1] at h
    rw [← h]
    norm_num
  · intro h1
    rw [h1] at h
    have h2 : (2 : ℤ) ^ k * ((shortcutStep^[k] n : ℕ) : ℤ) = 2 ^ k * 1 := by
      rw [h, mul_one]
    have h3 : ((shortcutStep^[k] n : ℕ) : ℤ) = 1 := mul_left_cancel₀ (by positivity) h2
    exact_mod_cast h3

/-- **Reaching `1` as a representation.** `n` reaches `1` iff `3^e n + num w = 2^k` for some
parity word `w` with `k` letters, `e` of them odd. -/
theorem reachesOne_iff_exists_word (n : ℕ) :
    ReachesOne n ↔ ∃ w : List Bool, (3 : ℤ) ^ ones w * (n : ℤ) + num w = 2 ^ w.length := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨word 1 k (n : ℤ), ?_⟩
    rw [ParityWordBounds.ones_word_natCast, length_word]
    exact (iterate_eq_one_iff k n).1 hk
  · rintro ⟨w, hw⟩
    have hword : word 1 w.length (n : ℤ) = w :=
      word_eq_of_dvd (d := 1) (by omega) w (n : ℤ) ⟨1, by rw [one_mul, mul_one]; exact hw⟩
    refine ⟨w.length, (iterate_eq_one_iff w.length n).2 ?_⟩
    rw [hword, ← ParityWordBounds.ones_word_natCast, hword]
    exact hw

/-! ## The inverse tree in terms of parity words -/

/-- If `3^e x + d · num w = 2^k y`, with `k` the length of `w`, then `x` has parity word `w` and
`T^k x = y`. -/
theorem iterate_eq_of_eq {d : ℤ} (hd : d % 2 = 1) (w : List Bool) {x y : ℤ}
    (h : 3 ^ ones w * x + d * num w = 2 ^ w.length * y) :
    word d w.length x = w ∧ (stepZ d)^[w.length] x = y := by
  have hw : word d w.length x = w := word_eq_of_dvd hd w x ⟨y, h⟩
  refine ⟨hw, ?_⟩
  have h1 := two_pow_mul_iterate d hd w.length x
  rw [hw, h] at h1
  exact mul_left_cancel₀ (by positivity) h1

/-- **Predecessors by parity word.** `y` has a `k`-step predecessor with parity word `w` iff
`3^e ∣ 2^k y - d · num w`. -/
theorem exists_iterate_eq_iff {d : ℤ} (hd : d % 2 = 1) (w : List Bool) (y : ℤ) :
    (∃ x : ℤ, word d w.length x = w ∧ (stepZ d)^[w.length] x = y) ↔
      (3 : ℤ) ^ ones w ∣ 2 ^ w.length * y - d * num w := by
  constructor
  · rintro ⟨x, hw, hy⟩
    have h := three_pow_dvd d hd w.length x
    rw [hw, hy] at h
    exact h
  · rintro ⟨q, hq⟩
    exact ⟨q, iterate_eq_of_eq hd w (by linear_combination -hq)⟩

/-- The predecessor with a given parity word is unique. -/
theorem eq_of_word_eq_of_iterate_eq {d : ℤ} (hd : d % 2 = 1) {k : ℕ} {x x' : ℤ}
    (hw : word d k x = word d k x') (hy : (stepZ d)^[k] x = (stepZ d)^[k] x') : x = x' := by
  have h1 := two_pow_mul_iterate d hd k x
  have h2 := two_pow_mul_iterate d hd k x'
  rw [hw, hy] at h1
  have h3 : (3 : ℤ) ^ ones (word d k x') * x = 3 ^ ones (word d k x') * x' := by
    linear_combination h2 - h1
  exact mul_left_cancel₀ (by positivity) h3

/-- Two points of period `k ≥ 1` of `3x + d` that agree modulo `2^k` are equal. -/
theorem eq_of_periodic_of_dvd {d : ℤ} (hd : d % 2 = 1) {k : ℕ} (hk : 0 < k) {x y : ℤ}
    (hx : (stepZ d)^[k] x = x) (hy : (stepZ d)^[k] y = y) (h : (2 : ℤ) ^ k ∣ x - y) : x = y := by
  have hw : word d k x = word d k y := (word_eq_word_iff hd k x y).2 h
  have h1 := den_mul_of_iterate hd hx
  have h2 := den_mul_of_iterate hd hy
  rw [hw] at h1
  have hne := ParityWordBounds.den_ne_zero (ParityWordBounds.word_ne_nil hk d y)
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- The shortcut map on `ℕ`: if `3^e n + num w = 2^k y`, then `T^k n = y`. -/
theorem shortcutIterate_eq_of_eq (w : List Bool) {n y : ℕ}
    (h : (3 : ℤ) ^ ones w * (n : ℤ) + num w = 2 ^ w.length * (y : ℤ)) :
    shortcutStep^[w.length] n = y := by
  have h1 := (iterate_eq_of_eq (d := 1) (by omega) w (x := (n : ℤ)) (y := (y : ℤ))
    (by rw [one_mul]; exact h)).2
  rw [iterate_stepZ_natCast] at h1
  exact_mod_cast h1

end CollatzConjecture.ParityWordCongruence
