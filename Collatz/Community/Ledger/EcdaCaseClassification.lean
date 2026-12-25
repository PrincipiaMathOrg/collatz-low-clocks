import Mathlib

/-!
[lean-b] EcdaCaseClassification: stage 2 companion to
EcdaAffineReduction (lean-26fc1fdc4cdf).  The (s,delta)
classification feeding the remaining cases, and the X/P
relations feeding case (0,1).  Abstract only: identification
with order values, d<a, and c>=2/3 cases remain open.
-/

namespace CollatzConjecture.EcdaCaseClassification

theorem v_add_y_ge_two_of_s_ge_two {s delta : ℕ} (hs : 2 ≤ s) :
    2 ≤ (3 / 2 : ℝ) ^ s + (1 / 2 : ℝ) ^ (s + delta) := by
  have h1 : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ s :=
    pow_le_pow_right₀ (by norm_num) hs
  have h2 : (0:ℝ) ≤ (1 / 2 : ℝ) ^ (s + delta) := by positivity
  nlinarith [h1, h2]

/-- V + Y < 2 with delta ≤ 1 forces (s,delta) ∈ {(0,0),(0,1),(1,1)}. -/
theorem classification {s delta : ℕ} (hd : delta ≤ 1)
    (h : (3 / 2 : ℝ) ^ s + (1 / 2 : ℝ) ^ (s + delta) < 2) :
    (s = 0 ∧ delta = 0) ∨ (s = 0 ∧ delta = 1) ∨ (s = 1 ∧ delta = 1) := by
  by_cases hs : 2 ≤ s
  · have := v_add_y_ge_two_of_s_ge_two (s := s) (delta := delta) hs
    linarith
  · interval_cases s <;> interval_cases delta
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · norm_num at h
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem xp_eq (a : ℕ) :
    (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a = (3 / 4 : ℝ) ^ a := by
  rw [← mul_pow]
  norm_num

theorem xp_le_of_a_ge_two {a : ℕ} (ha : 2 ≤ a) :
    (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a ≤ 9 / 16 := by
  rw [xp_eq]
  have h : (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  nlinarith [h]

theorem x_le_of_a_ge_two {a : ℕ} (ha : 2 ≤ a) :
    (1 / 2 : ℝ) ^ a ≤ 1 / 4 := by
  have h : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  nlinarith [h]

theorem x_le_half_of_a_ge_one {a : ℕ} (ha : 1 ≤ a) :
    (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
  have h : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  nlinarith [h]

theorem u_ge_one (d : ℕ) : (1:ℝ) ≤ (3 / 2 : ℝ) ^ d :=
  one_le_pow₀ (by norm_num)

end CollatzConjecture.EcdaCaseClassification
