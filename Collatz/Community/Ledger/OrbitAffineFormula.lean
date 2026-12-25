import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.GeneralizedStepCycles
import Collatz.Community.Ledger.ParityWordBounds

/-! # The explicit affine formula for `k` shortcut steps

`T = shortcutStep`, `b_i = T^i n % 2` the parity of the `i`-th point and
`e = shortcutOddCount k n`. The classical formula (Terras 1976, Everett 1977; Lagarias's 1985
survey, Lemma 2.1):

`2^k T^k n = 3^e n + Σ_{i < k} b_i · 3^(e_{i,k}) · 2^i`,

where `e_{i,k} = shortcutOddCount (k - 1 - i) (T^(i+1) n)` is the number of odd points strictly
after position `i` and before `k`.

* `num_word_eq_sum`: the numerator `num (word 1 k n)` of the parity word of the first `k` steps
  (`GeneralizedStepCycles`, `ParityWordBounds.two_pow_mul_shortcutIterate`) is this sum;
* `two_pow_mul_iterate_eq_sum`: the formula itself;
* `iterate_cycle_eq_sum`: a point of a cycle of length `k` satisfies
  `(2^k - 3^e) n = Σ_{i < k} b_i 3^(e_{i,k}) 2^i` (the Böhm–Sontacchi equation in parity form; for
  exponent words see `CycleWordBridge.cycleDenominator_mul_eq_sum`). -/

namespace CollatzConjecture.OrbitAffineFormula

open CollatzConjecture CollatzConjecture.GeneralizedStepCycles

/-- The offset `Σ_{i < k} b_i 3^(e_{i,k}) 2^i` of the affine map of the first `k` steps. -/
def offset (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k,
    shortcutStep^[i] n % 2 * 3 ^ shortcutOddCount (k - 1 - i) (shortcutStep^[i + 1] n) * 2 ^ i

theorem offset_zero (n : ℕ) : offset 0 n = 0 := by
  simp [offset]

/-- The front recursion: `offset (k + 1) n = b_0 3^(e_k(T n)) + 2 · offset k (T n)`. -/
theorem offset_succ (k n : ℕ) :
    offset (k + 1) n = 2 * offset k (shortcutStep n) +
      n % 2 * 3 ^ shortcutOddCount k (shortcutStep n) := by
  have hs : ∀ i ∈ Finset.range k,
      shortcutStep^[i + 1] n % 2 *
          3 ^ shortcutOddCount (k + 1 - 1 - (i + 1)) (shortcutStep^[i + 1 + 1] n) * 2 ^ (i + 1) =
        2 * (shortcutStep^[i] (shortcutStep n) % 2 *
          3 ^ shortcutOddCount (k - 1 - i) (shortcutStep^[i + 1] (shortcutStep n)) * 2 ^ i) := by
    intro i _
    have e : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    rw [e, Function.iterate_succ_apply shortcutStep i n,
      Function.iterate_succ_apply shortcutStep (i + 1) n, pow_succ]
    ring
  have h0 : shortcutStep^[0] n % 2 *
      3 ^ shortcutOddCount (k + 1 - 1 - 0) (shortcutStep^[0 + 1] n) * 2 ^ 0 =
        n % 2 * 3 ^ shortcutOddCount k (shortcutStep n) := by
    have e : k + 1 - 1 - 0 = k := by omega
    rw [e, pow_zero, Nat.mul_one]
    all_goals rfl
  unfold offset
  rw [Finset.sum_range_succ', Finset.sum_congr rfl hs, ← Finset.mul_sum, h0]

/-- The numerator of the parity word of the first `k` steps is the offset. -/
theorem num_word_eq_sum (k : ℕ) : ∀ n : ℕ, num (word 1 k (n : ℤ)) = (offset k n : ℤ) := by
  induction k with
  | zero =>
    intro n
    rw [offset_zero]
    all_goals first | rfl | simp [word, num]
  | succ k ih =>
    intro n
    have hw : word 1 (k + 1) (n : ℤ) =
        decide ((n : ℤ) % 2 = 1) :: word 1 k ((shortcutStep n : ℕ) : ℤ) := by
      rw [← stepZ_natCast n]
      all_goals rfl
    rw [hw, offset_succ]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hd : decide ((n : ℤ) % 2 = 1) = false := decide_eq_false (by omega)
      rw [hd, num_cons_false, ih (shortcutStep n), h0, Nat.zero_mul, Nat.add_zero, Nat.cast_mul,
        Nat.cast_ofNat]
    · have hd : decide ((n : ℤ) % 2 = 1) = true := decide_eq_true (by omega)
      rw [hd, num_cons_true, ih (shortcutStep n), ParityWordBounds.ones_word_natCast k
        (shortcutStep n), h1, Nat.one_mul]
      push_cast
      ring

/-- **The affine formula.** `2^k T^k n = 3^e n + Σ_{i < k} b_i 3^(e_{i,k}) 2^i`. -/
theorem two_pow_mul_iterate_eq_sum (k n : ℕ) :
    2 ^ k * shortcutStep^[k] n = 3 ^ shortcutOddCount k n * n + offset k n := by
  have h := ParityWordBounds.two_pow_mul_shortcutIterate k n
  rw [num_word_eq_sum k n] at h
  exact_mod_cast h

/-- A point of a cycle of length `k` solves `(2^k - 3^e) n = offset k n`. -/
theorem iterate_cycle_eq_sum {k n : ℕ} (hc : shortcutStep^[k] n = n) :
    ((2 : ℤ) ^ k - 3 ^ shortcutOddCount k n) * (n : ℤ) = (offset k n : ℤ) := by
  have h := two_pow_mul_iterate_eq_sum k n
  rw [hc] at h
  have h' : (2 : ℤ) ^ k * (n : ℤ) = 3 ^ shortcutOddCount k n * (n : ℤ) + (offset k n : ℤ) := by
    exact_mod_cast h
  linear_combination h'

end CollatzConjecture.OrbitAffineFormula
