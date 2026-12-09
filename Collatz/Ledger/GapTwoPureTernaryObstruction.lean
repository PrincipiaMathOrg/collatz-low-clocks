import Collatz.Ledger.GapTwoSignedCorner

/-! At the ternary center two, a uniform smaller affine comparison
cannot meet the lower endpoint at a matching coefficient. -/

namespace CollatzConjecture

open Function

private theorem gapTwoSignedStep_le_zero {x : ℤ} (hx : x ≤ 0) :
    gapTwoSignedStep x ≤ 0 := by
  unfold gapTwoSignedStep
  split_ifs <;> omega

/-- A nonpositive signed start cannot visit a positive integer. -/
theorem gapTwoSignedIterate_le_zero (n : ℕ) {x : ℤ} (hx : x ≤ 0) :
    gapTwoSignedStep^[n] x ≤ 0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih (gapTwoSignedStep_le_zero hx)

private theorem gapTwoSignedStep_grade_bound (x : ℤ) :
    (if x % 2 = 0 then 1 else 3) * x ≤ 2 * gapTwoSignedStep x := by
  unfold gapTwoSignedStep
  split_ifs <;> omega

/-- The signed shortcut affine correction is nonnegative at every clock. -/
theorem gapTwoSignedIterate_grade_bound (n : ℕ) (x : ℤ) :
    (3 : ℤ) ^ (gapTwoSignedOddCount n x) * x ≤ 2 ^ n * gapTwoSignedStep^[n] x := by
  induction n generalizing x with
  | zero => simp [gapTwoSignedOddCount]
  | succ n ih =>
    have hpow : (3 : ℤ) ^ (if x % 2 = 0 then (0 : ℕ) else 1) =
        (if x % 2 = 0 then 1 else 3) := by
      split_ifs <;> norm_num
    rw [gapTwoSignedOddCount, iterate_succ_apply, pow_add, hpow, pow_succ]
    calc
      _ = (3 : ℤ) ^ gapTwoSignedOddCount n (gapTwoSignedStep x) *
          ((if x % 2 = 0 then 1 else 3) * x) := by ring
      _ ≤ (3 : ℤ) ^ gapTwoSignedOddCount n (gapTwoSignedStep x) *
          (2 * gapTwoSignedStep x) :=
        mul_le_mul_of_nonneg_left (gapTwoSignedStep_grade_bound x) (by positivity)
      _ ≤ 2 ^ n * 2 * gapTwoSignedStep^[n] (gapTwoSignedStep x) := by
        convert mul_le_mul_of_nonneg_right (ih (gapTwoSignedStep x))
          (by norm_num : (0 : ℤ) ≤ 2) using 1 <;> ring

/-- At a uniform ternary chart containing two, neither side of an admissible
smaller comparison can enter the lower endpoint at its matching affine
coefficient. Equal leading coefficients require a strictly smaller
specialized intercept. -/
theorem gapTwoPureTernary_no_incident_at_two (i a t : ℕ) (r : ℤ)
    (hres : r % 3 = 2) (hsize : (2 : ℤ) ^ i * 3 ^ a ≤ 3 ^ t)
    (htie : (2 : ℤ) ^ i * 3 ^ a = 3 ^ t → r < 2) :
    ¬ ((a + gapTwoSignedOddCount i r = t ∧ gapTwoSignedStep^[i] r = 2) ∨
      (a + 2 + gapTwoSignedOddCount i (9 * r + 2) = t ∧
        gapTwoSignedStep^[i] (9 * r + 2) = 2)) := by
  rintro (⟨hmatch, hreach⟩ | ⟨hmatch, hreach⟩)
  · let k := gapTwoSignedOddCount i r
    change a + k = t at hmatch
    have hr : 2 ≤ r := by
      by_contra! h
      have hn : r ≤ 0 := by omega
      have h0 := gapTwoSignedIterate_le_zero i hn
      omega
    have hcoeff : (2 : ℤ) ^ i ≤ 3 ^ k := by
      rw [← hmatch, pow_add, mul_comm ((3 : ℤ) ^ a)  (3 ^ k)] at hsize
      by_contra! hbad
      exact (not_lt_of_ge hsize) (mul_lt_mul_of_pos_right hbad (by positivity))
    have hb := gapTwoSignedIterate_grade_bound i r
    change (3 : ℤ) ^ k * r ≤ 2 ^ i * gapTwoSignedStep^[i] r at hb
    rw [hreach] at hb
    have hkn : 0 ≤ (3 : ℤ) ^ k := by positivity
    have hone : (3 : ℤ) ^ k * 2 ≤ 2 ^ i * 2 :=
      (mul_le_mul_of_nonneg_left hr hkn).trans hb
    have heq : (2 : ℤ) ^ i = 3 ^ k := by linarith
    apply (not_lt_of_ge hr)
    apply htie
    rw [heq, ← hmatch, pow_add]
    ring
  · let k := gapTwoSignedOddCount i (9 * r + 2)
    change a + 2 + k = t at hmatch
    have hr : 2 ≤ r := by
      by_contra! h
      have hn : 9 * r + 2 ≤ 0 := by omega
      have h0 := gapTwoSignedIterate_le_zero i hn
      omega
    have hsize' : (2 : ℤ) ^ i * 3 ^ a ≤ (9 * 3 ^ k) * 3 ^ a := calc
      _ ≤ 3 ^ t := hsize
      _ = _ := by rw [← hmatch, pow_add, pow_add]; ring
    have hcoeff : (2 : ℤ) ^ i ≤ 9 * 3 ^ k := by
      by_contra! hbad
      exact (not_lt_of_ge hsize') (mul_lt_mul_of_pos_right hbad (by positivity))
    have hb := gapTwoSignedIterate_grade_bound i (9 * r + 2)
    change (3 : ℤ) ^ k * (9 * r + 2) ≤ 2 ^ i * gapTwoSignedStep^[i] (9 * r + 2) at hb
    rw [hreach] at hb
    have hkp : 0 < (3 : ℤ) ^ k := by positivity
    have hc : (20 : ℤ) * 3 ^ k ≤ 18 * 3 ^ k := calc
      _ = 3 ^ k * 20 := by ring
      _ ≤ 3 ^ k * (9 * r + 2) := mul_le_mul_of_nonneg_left (by omega) hkp.le
      _ ≤ 2 ^ i * 2 := hb
      _ ≤ (9 * 3 ^ k) * 2 :=
        mul_le_mul_of_nonneg_right hcoeff (by norm_num)
      _ = _ := by ring
    exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right (by norm_num) hkp)

#print axioms gapTwoSignedIterate_le_zero
#print axioms gapTwoSignedIterate_grade_bound
#print axioms gapTwoPureTernary_no_incident_at_two

end CollatzConjecture
