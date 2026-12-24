import Mathlib

/-!
# Abstract e = 0 tuple `w` formula

Pure algebra for the sibling tuple equation
`(3^a * w + B) * 2^q = (2^m * w - 1) * 2^p` with `s = p - q`, `q ≤ p`:
cancelling `2^q` gives `w * (2^(m+s) - 3^a) = 2^s + B`, i.e. an actual
`e = 0` join forces the Pillai-type gap `2^(m+s) - 3^a = (2^s + B) / w`.
The delegated hypothesis `q = 0 ∨ m = 0` is not needed; the stated form
is proved as a corollary of the unconditional identity, together with the
converse (the two equations are equivalent) and the divisibility reading.
Abstract algebra only: no positivity, Step, or `S` claim.
-/

namespace EZeroTupleWFormula

/-- Unconditional form: the tuple equation implies the `w` formula,
with no `q = 0 ∨ m = 0` hypothesis needed. -/
theorem w_formula {a m p q : ℕ} {B w : ℤ} (hqp : q ≤ p)
    (h : (3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p) :
    w * (2 ^ (m + (p - q)) - 3 ^ a) = 2 ^ (p - q) + B := by
  have hpow : (2 : ℤ) ^ p = 2 ^ q * 2 ^ (p - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hqp]
  have h2q : (2 : ℤ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
  have h' : 3 ^ a * w + B = (2 ^ m * w - 1) * 2 ^ (p - q) := by
    apply mul_right_cancel₀ h2q
    rw [h, hpow]
    ring
  have key : w * ((2 : ℤ) ^ m * 2 ^ (p - q) - 3 ^ a) = 2 ^ (p - q) + B := by
    linear_combination -h'
  rwa [← pow_add] at key

/-- The delegated statement, with its `q = 0 ∨ m = 0` hypothesis
(which the proof does not need). -/
theorem w_formula_of_q_eq_zero_or_m_eq_zero {a m p q : ℕ} {B w : ℤ}
    (hqp : q ≤ p) (_hcase : q = 0 ∨ m = 0)
    (h : (3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p) :
    w * (2 ^ (m + (p - q)) - 3 ^ a) = 2 ^ (p - q) + B :=
  w_formula hqp h

/-- Converse: the `w` formula implies the tuple equation. -/
theorem tuple_eq_of_w_formula {a m p q : ℕ} {B w : ℤ} (hqp : q ≤ p)
    (h : w * (2 ^ (m + (p - q)) - 3 ^ a) = 2 ^ (p - q) + B) :
    (3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p := by
  have hpow : (2 : ℤ) ^ p = 2 ^ q * 2 ^ (p - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hqp]
  rw [pow_add] at h
  rw [hpow]
  linear_combination (-(2 : ℤ) ^ q) * h

/-- The two equations are equivalent (given `q ≤ p`). -/
theorem tuple_eq_iff_w_formula {a m p q : ℕ} {B w : ℤ} (hqp : q ≤ p) :
    ((3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p) ↔
      w * (2 ^ (m + (p - q)) - 3 ^ a) = 2 ^ (p - q) + B :=
  ⟨w_formula hqp, tuple_eq_of_w_formula hqp⟩

/-- Divisibility reading: `w` divides `2^s + B`. -/
theorem w_dvd {a m p q : ℕ} {B w : ℤ} (hqp : q ≤ p)
    (h : (3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p) :
    w ∣ 2 ^ (p - q) + B :=
  ⟨2 ^ (m + (p - q)) - 3 ^ a, (w_formula hqp h).symm⟩

/-- Divisibility reading: the Pillai gap `2^(m+s) - 3^a` divides `2^s + B`. -/
theorem gap_dvd {a m p q : ℕ} {B w : ℤ} (hqp : q ≤ p)
    (h : (3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p) :
    (2 ^ (m + (p - q)) - 3 ^ a) ∣ 2 ^ (p - q) + B :=
  ⟨w, by rw [mul_comm]; exact (w_formula hqp h).symm⟩

/-- If `w ≠ 0`, the gap is exactly `(2^s + B) / w` in `ℚ`. -/
theorem gap_eq_div {a m p q : ℕ} {B w : ℤ} (hqp : q ≤ p) (hw : w ≠ 0)
    (h : (3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p) :
    ((2 ^ (m + (p - q)) - 3 ^ a : ℤ) : ℚ) = (2 ^ (p - q) + B : ℤ) / w := by
  have hform := w_formula hqp h
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  field_simp
  have hcast : ((w * (2 ^ (m + (p - q)) - 3 ^ a) : ℤ) : ℚ)
      = ((2 ^ (p - q) + B : ℤ) : ℚ) := by exact_mod_cast hform
  push_cast at hcast ⊢
  linear_combination hcast

end EZeroTupleWFormula
