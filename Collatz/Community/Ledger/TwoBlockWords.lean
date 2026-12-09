import Mathlib
import Collatz.Ledger.CycleFormula

/-!
# Words made of two repeated blocks: `u^a v^b`

For exponent words `u`, `v` write `N` for `wordNumerator`, `D` for `cycleDenominator` and
`E(u, v) = N(u) D(v) - N(v) D(u)` (`crossTerm`; it is zero exactly when `u` and `v` have the same
root).  The numerator of a repeated block is a geometric sum,

* `D(u) N(u^n) = N(u) (2^(n sum u) - 3^(n |u|))`                       (`geom`),

and for `w = u^a v^b`, with `X = 2^(a sum u)`, `Y = 3^(a |u|)`, `Z = 2^(b sum v)`, `T = 3^(b |v|)`:

* `D(u) D(v) N(w) = T (X - Y) E(u, v) + N(v) D(u) D(w)`                (`numerator_two_blocks`),
* `D(u) D(v) N(w) = - X (Z - T) E(u, v) + N(u) D(v) D(w)`              (`numerator_two_blocks'`).

Hence, if the root of `w` is an integer (and `D(w) > 0`),

* `D(w) ∣ (X - Y) E(u, v)`   and   `D(w) ∣ (Z - T) E(u, v)`           (`dvd_of_integral`).

For `u = [1]`, `v = [c]` this is the divisibility behind `TwoRunWords`.  The statement is an
identity for every pair of blocks; it says nothing about words that are not of the form `u^a v^b`.
-/

namespace CollatzConjecture
namespace TwoBlockWords

open List

/-- The word `u^n`. -/
def blockPow (u : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => u ++ blockPow u n

theorem sum_blockPow (u : List ℕ) (n : ℕ) : (blockPow u n).sum = n * u.sum := by
  induction n with
  | zero => simp [blockPow]
  | succ n ih => simp only [blockPow, sum_append, ih]; ring

theorem length_blockPow (u : List ℕ) (n : ℕ) : (blockPow u n).length = n * u.length := by
  induction n with
  | zero => simp [blockPow]
  | succ n ih => simp only [blockPow, length_append, ih]; ring

/-- `E(u, v) = N(u) D(v) - N(v) D(u)`. -/
def crossTerm (u v : List ℕ) : ℤ :=
  (wordNumerator u : ℤ) * cycleDenominator v - (wordNumerator v : ℤ) * cycleDenominator u

/-- The numerator of `u^n` is a geometric sum. -/
theorem geom (u : List ℕ) (n : ℕ) :
    cycleDenominator u * (wordNumerator (blockPow u n) : ℤ) =
      (wordNumerator u : ℤ) * ((2 ^ u.sum) ^ n - (3 ^ u.length) ^ n) := by
  induction n with
  | zero => simp [blockPow, wordNumerator]
  | succ n ih =>
    simp only [cycleDenominator] at ih ⊢
    have e : wordNumerator (blockPow u (n + 1)) =
        3 ^ (blockPow u n).length * wordNumerator u +
          2 ^ u.sum * wordNumerator (blockPow u n) := wordNumerator_append u (blockPow u n)
    rw [e, length_blockPow]
    push_cast
    rw [pow_mul' (3 : ℤ) n u.length]
    linear_combination (2 ^ u.sum : ℤ) * ih

theorem cycleDenominator_two_blocks (u v : List ℕ) (a b : ℕ) :
    cycleDenominator (blockPow u a ++ blockPow v b) =
      (2 ^ u.sum) ^ a * (2 ^ v.sum) ^ b - (3 ^ u.length) ^ a * (3 ^ v.length) ^ b := by
  simp only [cycleDenominator, sum_append, length_append, sum_blockPow, length_blockPow]
  rw [pow_add, pow_add, pow_mul' (2 : ℤ) a u.sum, pow_mul' (2 : ℤ) b v.sum,
    pow_mul' (3 : ℤ) a u.length, pow_mul' (3 : ℤ) b v.length]

theorem wordNumerator_two_blocks (u v : List ℕ) (a b : ℕ) :
    (wordNumerator (blockPow u a ++ blockPow v b) : ℤ) =
      (3 ^ v.length) ^ b * (wordNumerator (blockPow u a) : ℤ) +
        (2 ^ u.sum) ^ a * (wordNumerator (blockPow v b) : ℤ) := by
  rw [wordNumerator_append, length_blockPow, sum_blockPow]
  push_cast
  rw [pow_mul' (3 : ℤ) b v.length, pow_mul' (2 : ℤ) a u.sum]

/-- First form of the numerator of `u^a v^b` modulo its denominator. -/
theorem numerator_two_blocks (u v : List ℕ) (a b : ℕ) :
    cycleDenominator u * cycleDenominator v *
        (wordNumerator (blockPow u a ++ blockPow v b) : ℤ) =
      (3 ^ v.length) ^ b * ((2 ^ u.sum) ^ a - (3 ^ u.length) ^ a) * crossTerm u v +
        (wordNumerator v : ℤ) * cycleDenominator u *
          cycleDenominator (blockPow u a ++ blockPow v b) := by
  have hu := geom u a
  have hv := geom v b
  rw [cycleDenominator_two_blocks, wordNumerator_two_blocks]
  simp only [crossTerm, cycleDenominator] at hu hv ⊢
  linear_combination ((3 ^ v.length) ^ b * (2 ^ v.sum - 3 ^ v.length) : ℤ) * hu +
    ((2 ^ u.sum) ^ a * (2 ^ u.sum - 3 ^ u.length) : ℤ) * hv

/-- Second form of the numerator of `u^a v^b` modulo its denominator. -/
theorem numerator_two_blocks' (u v : List ℕ) (a b : ℕ) :
    cycleDenominator u * cycleDenominator v *
        (wordNumerator (blockPow u a ++ blockPow v b) : ℤ) =
      -((2 ^ u.sum) ^ a * ((2 ^ v.sum) ^ b - (3 ^ v.length) ^ b) * crossTerm u v) +
        (wordNumerator u : ℤ) * cycleDenominator v *
          cycleDenominator (blockPow u a ++ blockPow v b) := by
  have hu := geom u a
  have hv := geom v b
  rw [cycleDenominator_two_blocks, wordNumerator_two_blocks]
  simp only [crossTerm, cycleDenominator] at hu hv ⊢
  linear_combination ((3 ^ v.length) ^ b * (2 ^ v.sum - 3 ^ v.length) : ℤ) * hu +
    ((2 ^ u.sum) ^ a * (2 ^ u.sum - 3 ^ u.length) : ℤ) * hv

/-- A positive cycle denominator is prime to 3. -/
theorem isCoprime_three (w : List ℕ) (hd : 0 < cycleDenominator w) :
    IsCoprime (cycleDenominator w) 3 := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons x t =>
    have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    have h := (h23.pow_left (m := (x :: t).sum)).add_mul_left_left (-(3 ^ t.length))
    have e : cycleDenominator (x :: t) = 2 ^ (x :: t).sum + 3 * (-(3 ^ t.length)) := by
      simp only [cycleDenominator, length_cons]; ring
    rw [e]; exact h

/-- A positive cycle denominator is odd. -/
theorem isCoprime_two (w : List ℕ) (hd : 0 < cycleDenominator w) :
    IsCoprime (cycleDenominator w) 2 := by
  have hd' : (3 : ℤ) ^ w.length < 2 ^ w.sum := by
    have h := hd
    simp only [cycleDenominator] at h
    linarith
  obtain ⟨n, hn⟩ : ∃ n, w.sum = n + 1 := by
    rcases Nat.eq_zero_or_pos w.sum with h0 | h0
    · rw [h0, pow_zero] at hd'
      have : (1 : ℤ) ≤ 3 ^ w.length := one_le_pow₀ (by norm_num)
      linarith
    · exact ⟨w.sum - 1, by omega⟩
  have h32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h := ((h32.pow_left (m := w.length)).neg_left).add_mul_left_left (2 ^ n)
  have e : cycleDenominator w = -(3 ^ w.length) + 2 * 2 ^ n := by
    simp only [cycleDenominator, hn]; ring
  rw [e]; exact h

/-- An integral root means that the denominator divides the numerator, in `ℤ`. -/
theorem dvd_of_den_eq_one (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hden : (cycleRoot w).den = 1) : cycleDenominator w ∣ (wordNumerator w : ℤ) := by
  have hnat := (cycleRoot_den_eq_one_iff_dvd w hd).mp hden
  have hadd := cycleDenominatorNat_add w hd
  have hcast : (cycleDenominatorNat w : ℤ) = cycleDenominator w := by
    have h : ((cycleDenominatorNat w + 3 ^ w.length : ℕ) : ℤ) = ((2 ^ w.sum : ℕ) : ℤ) := by
      rw [hadd]
    push_cast at h
    simp only [cycleDenominator]
    linarith
  rw [← hcast]
  exact Int.natCast_dvd_natCast.mpr hnat

/-- If the denominator of `u^a v^b` divides its numerator, it divides
`(2^(a sum u) - 3^(a |u|)) E(u, v)`. -/
theorem dvd_left (u v : List ℕ) (a b : ℕ)
    (hd : 0 < cycleDenominator (blockPow u a ++ blockPow v b))
    (hdvd : cycleDenominator (blockPow u a ++ blockPow v b) ∣
      (wordNumerator (blockPow u a ++ blockPow v b) : ℤ)) :
    cycleDenominator (blockPow u a ++ blockPow v b) ∣
      ((2 ^ u.sum) ^ a - (3 ^ u.length) ^ a) * crossTerm u v := by
  have hc : IsCoprime (cycleDenominator (blockPow u a ++ blockPow v b))
      (((3 : ℤ) ^ v.length) ^ b) := ((isCoprime_three _ hd).pow_right).pow_right
  have h2 : cycleDenominator (blockPow u a ++ blockPow v b) ∣
      cycleDenominator u * cycleDenominator v *
        (wordNumerator (blockPow u a ++ blockPow v b) : ℤ) := Dvd.dvd.mul_left hdvd _
  rw [numerator_two_blocks] at h2
  have h3 : cycleDenominator (blockPow u a ++ blockPow v b) ∣
      (wordNumerator v : ℤ) * cycleDenominator u *
        cycleDenominator (blockPow u a ++ blockPow v b) := dvd_mul_left _ _
  have h4 := (dvd_add_left h3).mp h2
  rw [mul_assoc] at h4
  exact hc.dvd_of_dvd_mul_left h4

/-- If the denominator of `u^a v^b` divides its numerator, it divides
`(2^(b sum v) - 3^(b |v|)) E(u, v)`. -/
theorem dvd_right (u v : List ℕ) (a b : ℕ)
    (hd : 0 < cycleDenominator (blockPow u a ++ blockPow v b))
    (hdvd : cycleDenominator (blockPow u a ++ blockPow v b) ∣
      (wordNumerator (blockPow u a ++ blockPow v b) : ℤ)) :
    cycleDenominator (blockPow u a ++ blockPow v b) ∣
      ((2 ^ v.sum) ^ b - (3 ^ v.length) ^ b) * crossTerm u v := by
  have hc : IsCoprime (cycleDenominator (blockPow u a ++ blockPow v b))
      (((2 : ℤ) ^ u.sum) ^ a) := ((isCoprime_two _ hd).pow_right).pow_right
  have h2 : cycleDenominator (blockPow u a ++ blockPow v b) ∣
      cycleDenominator u * cycleDenominator v *
        (wordNumerator (blockPow u a ++ blockPow v b) : ℤ) := Dvd.dvd.mul_left hdvd _
  rw [numerator_two_blocks'] at h2
  have h3 : cycleDenominator (blockPow u a ++ blockPow v b) ∣
      (wordNumerator u : ℤ) * cycleDenominator v *
        cycleDenominator (blockPow u a ++ blockPow v b) := dvd_mul_left _ _
  have h4 := (dvd_neg).mp ((dvd_add_left h3).mp h2)
  rw [mul_assoc] at h4
  exact hc.dvd_of_dvd_mul_left h4

/-- An integral root of `u^a v^b` forces both divisibilities. -/
theorem dvd_of_integral (u v : List ℕ) (a b : ℕ)
    (hd : 0 < cycleDenominator (blockPow u a ++ blockPow v b))
    (hden : (cycleRoot (blockPow u a ++ blockPow v b)).den = 1) :
    cycleDenominator (blockPow u a ++ blockPow v b) ∣
        ((2 ^ u.sum) ^ a - (3 ^ u.length) ^ a) * crossTerm u v ∧
      cycleDenominator (blockPow u a ++ blockPow v b) ∣
        ((2 ^ v.sum) ^ b - (3 ^ v.length) ^ b) * crossTerm u v :=
  ⟨dvd_left u v a b hd (dvd_of_den_eq_one _ hd hden),
    dvd_right u v a b hd (dvd_of_den_eq_one _ hd hden)⟩

#print axioms geom
#print axioms numerator_two_blocks
#print axioms numerator_two_blocks'
#print axioms isCoprime_three
#print axioms isCoprime_two
#print axioms dvd_of_den_eq_one
#print axioms dvd_left
#print axioms dvd_right
#print axioms dvd_of_integral

end TwoBlockWords
end CollatzConjecture
