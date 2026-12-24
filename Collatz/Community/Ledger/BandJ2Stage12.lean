import Mathlib
import Collatz.Community.Ledger.BandJ2Stage10
import Collatz.Community.Ledger.BandJ2Stage11

/-! Stage12 lean-282e40ac071f: concrete-alpha instantiation. With
alpha = (3/2)^(m+2) * (1/2)^a and t = (2/3)^(m+2), stage11 gives
alpha * t = (1/2)^a, so alpha versus any threshold T is exactly
(1/2)^a versus T * t. Extreme cases: a = 0, m >= 6 gives
alpha >= (3/2)^8 > 8/3, so all six j=2 gaps are negative;
a >= m + 3 gives alpha <= (1/2) * (3/4)^(m+2) <= 1/2 < 32/27,
so all six are positive. Concrete CDEA predicate identification
NOT in this file; persistence/gamma/StepOnS NOT established. -/
namespace BandJ2Stage12

open BandJ2Stage1 BandJ2Stage8 BandJ2Stage10 BandJ2Stage11

theorem alpha_gt_iff (m a : ℕ) {T : ℝ} :
    T < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a
      ↔ T * (2 / 3 : ℝ) ^ (m + 2) < (1 / 2) ^ a := by
  have ht : (0 : ℝ) < (2 / 3) ^ (m + 2) := pow_pos (by norm_num) _
  constructor
  · intro h
    have h2 := mul_lt_mul_of_pos_right h ht
    rwa [alpha_mul_t] at h2
  · intro h
    by_contra hle
    push_neg at hle
    have h2 := mul_le_mul_of_nonneg_right hle (le_of_lt ht)
    rw [alpha_mul_t] at h2
    linarith

theorem alpha_lt_iff (m a : ℕ) {T : ℝ} :
    (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a < T
      ↔ (1 / 2 : ℝ) ^ a < T * (2 / 3) ^ (m + 2) := by
  have ht : (0 : ℝ) < (2 / 3) ^ (m + 2) := pow_pos (by norm_num) _
  constructor
  · intro h
    have h2 := mul_lt_mul_of_pos_right h ht
    rwa [alpha_mul_t] at h2
  · intro h
    by_contra hle
    push_neg at hle
    have h2 := mul_le_mul_of_nonneg_right hle (le_of_lt ht)
    rw [alpha_mul_t] at h2
    linarith

theorem alpha_eq_iff (m a : ℕ) {T : ℝ} :
    (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a = T
      ↔ (1 / 2 : ℝ) ^ a = T * (2 / 3) ^ (m + 2) := by
  have ht : (0 : ℝ) < (2 / 3) ^ (m + 2) := pow_pos (by norm_num) _
  constructor
  · intro h
    have h2 := congrArg (· * (2 / 3 : ℝ) ^ (m + 2)) h
    rwa [alpha_mul_t] at h2
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 := (alpha_lt_iff m a).mp hlt
      linarith
    · have h2 := (alpha_gt_iff m a).mp hgt
      linarith

theorem alpha_ge_of_a_eq_zero {m : ℕ} (hm : 6 ≤ m) :
    (8 / 3 : ℝ) < (3 / 2) ^ (m + 2) * (1 / 2) ^ (0 : ℕ) := by
  simp only [pow_zero, mul_one]
  have h : (3 / 2 : ℝ) ^ 8 ≤ (3 / 2) ^ (m + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  refine lt_of_lt_of_le (by norm_num) h

theorem alpha_le_half_of_a_ge {m a : ℕ} (ha : m + 3 ≤ a) :
    (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a ≤ 1 / 2 := by
  have h1 : (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ (m + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have h2 : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a
      ≤ (3 / 2) ^ (m + 2) * (1 / 2) ^ (m + 3) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (m + 3)
      = (1 / 2) * (3 / 4) ^ (m + 2) := by
    calc (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (m + 3)
        = ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (m + 2)) * (1 / 2) := by
          rw [show m + 3 = (m + 2) + 1 from rfl, pow_succ]; ring
      _ = (1 / 2) * (3 / 4) ^ (m + 2) := by
          rw [← mul_pow]; ring_nf
  have h4 : (3 / 4 : ℝ) ^ (m + 2) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a
      ≤ (1 / 2) * (3 / 4) ^ (m + 2) := by rwa [h3] at h2
    _ ≤ 1 / 2 := by linarith

theorem all_neg_concrete_alpha_a_zero {m : ℕ} (hm : 6 ≤ m) :
    gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (0 : ℕ))
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (0 : ℕ))
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (0 : ℕ))
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (0 : ℕ))
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (0 : ℕ))
        ((2 / 3) ^ (m + 2)) < 0 ∧
      gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ (0 : ℕ))
        ((2 / 3) ^ (m + 2)) < 0 :=
  all_neg_of_alpha_gt hm (alpha_ge_of_a_eq_zero hm)

theorem all_pos_concrete_alpha_a_ge {m a : ℕ} (hm : 6 ≤ m)
    (ha : m + 3 ≤ a) :
    0 < gapD2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_1 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapD2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_2 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapD2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) ∧
      0 < gapE2_3 ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a)
        ((2 / 3) ^ (m + 2)) :=
  all_pos_of_alpha_lt hm
    (lt_of_le_of_lt (alpha_le_half_of_a_ge ha) (by norm_num))

end BandJ2Stage12
