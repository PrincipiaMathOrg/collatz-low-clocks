import Mathlib

/-! # A Farey pair excludes all cycles with few odd steps in one numeric check

A cycle of the shortcut map with `e` odd steps, period `k` and every point `≥ m` satisfies
`3^e < 2^k` and `2^k m^e ≤ (3m+1)^e`, so `log₂ 3 < k/e ≤ log₂ (3 + 1/m)`.

Let `p'/q' < p/q` be Farey neighbours (`p q' = p' q + 1`) with `2^p' < 3^q'` (`p'/q' < log₂ 3`)
and `(3m+1)^q < 2^p m^q` (`log₂ (3 + 1/m) < p/q`). A fraction strictly between Farey neighbours
has denominator at least `q + q'` (`farey_gap`), so no `k/e` with `0 < e < q + q'` fits
(`excludes`), and `e ≥ q + q'` forces `k ≥ p + p'` (`period_ge`). The exclusion persists for
larger `m` (`mono`). This is the continued-fraction argument of Eliahou's cycle-length bound; with
consecutive convergents (or a semiconvergent) of `log₂ 3` one check replaces a table over all `e`.
-/

namespace CollatzConjecture.FareyCycleCertificate

/-- A fraction `k/e` with `p'/q' < k/e` and `e < q + q'` is at least `p/q`. -/
theorem farey_gap {p q p' q' k e : ℕ} (hdet : p * q' = p' * q + 1) (h1 : p' * e < k * q')
    (he : e < q + q') : p * e ≤ k * q := by
  by_contra h
  push Not at h
  have a1 : (k * q + 1) * q' ≤ p * e * q' := Nat.mul_le_mul_right q' h
  have a2 : (p' * e + 1) * q ≤ k * q' * q := Nat.mul_le_mul_right q h1
  have a3 : p * q' * e = (p' * q + 1) * e := by rw [hdet]
  nlinarith

/-- `p'/q' < log₂ 3 < k/e` as an inequality of integers. -/
theorem exponent_ratio {p' q' k e : ℕ} (h : 2 ^ p' < 3 ^ q') (h3 : 3 ^ e < 2 ^ k) (he : 0 < e) :
    p' * e < k * q' := by
  have a : (2 ^ p') ^ e < (3 ^ q') ^ e := Nat.pow_lt_pow_left h (by omega)
  have b : (3 ^ e) ^ q' ≤ (2 ^ k) ^ q' := Nat.pow_le_pow_left h3.le q'
  rw [← pow_mul] at a b
  rw [← pow_mul] at a b
  rw [mul_comm q' e] at a
  by_contra hc
  push Not at hc
  exact absurd (lt_of_lt_of_le a b) (not_lt.2 (Nat.pow_le_pow_right (by norm_num) hc))

/-- **Farey exclusion.** No `(k, e)` with `0 < e < q + q'` and `3^e < 2^k` passes the product
bound at level `m`. -/
theorem excludes {m p q p' q' : ℕ} (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (hnum : (3 * m + 1) ^ q < 2 ^ p * m ^ q) {k e : ℕ} (he0 : 0 < e) (he : e < q + q')
    (h3 : 3 ^ e < 2 ^ k) : (3 * m + 1) ^ e < 2 ^ k * m ^ e := by
  have hpe := farey_gap hdet (exponent_ratio hlow h3 he0) he
  have a : ((3 * m + 1) ^ q) ^ e < (2 ^ p * m ^ q) ^ e := Nat.pow_lt_pow_left hnum (by omega)
  have b : 2 ^ (p * e) ≤ 2 ^ (k * q) := Nat.pow_le_pow_right (by norm_num) hpe
  have c : (2 ^ p * m ^ q) ^ e ≤ (2 ^ k * m ^ e) ^ q := by
    calc (2 ^ p * m ^ q) ^ e = 2 ^ (p * e) * m ^ (q * e) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (k * q) * m ^ (q * e) := Nat.mul_le_mul_right _ b
      _ = (2 ^ k * m ^ e) ^ q := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q e]
  have d : ((3 * m + 1) ^ e) ^ q < (2 ^ k * m ^ e) ^ q := by
    rw [← pow_mul, mul_comm e q, pow_mul]
    exact lt_of_lt_of_le a c
  by_contra hc
  push Not at hc
  exact absurd d (not_lt.2 (Nat.pow_le_pow_left hc q))

/-- With at least `q + q'` odd steps the period is at least `p + p'`. -/
theorem period_ge {p q p' q' k e : ℕ} (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (he : q + q' ≤ e) (h3 : 3 ^ e < 2 ^ k) : p + p' ≤ k := by
  have hq' : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with rfl | h
    · simp at hlow
    · exact h
  have h1 := exponent_ratio hlow h3 (by omega)
  have h2 : p' * (q + q') ≤ p' * e := Nat.mul_le_mul_left _ he
  rw [mul_add] at h2
  have h4 : (p + p') * q' ≤ k * q' := by
    rw [add_mul]
    omega
  exact Nat.le_of_mul_le_mul_right h4 hq'

/-- The exclusion at level `m` persists at every level `m' ≥ m`. -/
theorem mono {m m' k e : ℕ} (hm : m ≤ m') (h : (3 * m + 1) ^ e < 2 ^ k * m ^ e) :
    (3 * m' + 1) ^ e < 2 ^ k * m' ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using h
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp [Nat.ne_of_gt he] at h
    · exact h0
  have h1 : ((3 * m' + 1) * m) ^ e ≤ ((3 * m + 1) * m') ^ e :=
    Nat.pow_le_pow_left (by nlinarith) e
  rw [mul_pow, mul_pow] at h1
  have h2 : (3 * m + 1) ^ e * m' ^ e < 2 ^ k * m ^ e * m' ^ e :=
    Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) e)
  have h3 : (3 * m' + 1) ^ e * m ^ e < 2 ^ k * m' ^ e * m ^ e := by
    calc (3 * m' + 1) ^ e * m ^ e ≤ (3 * m + 1) ^ e * m' ^ e := h1
      _ < 2 ^ k * m ^ e * m' ^ e := h2
      _ = 2 ^ k * m' ^ e * m ^ e := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

end CollatzConjecture.FareyCycleCertificate
