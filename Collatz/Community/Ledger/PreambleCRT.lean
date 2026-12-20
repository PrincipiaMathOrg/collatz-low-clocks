import Mathlib

namespace CollatzConjecture.PreambleCRT

/-- The CRT family parameter: `f = 17 + 243t`. -/
def famF (t : ℕ) : ℕ := 17 + 243 * t

/-- `B = (16f - 2) / 27 = 10 + 144t`. -/
def famB (t : ℕ) : ℕ := 10 + 144 * t

/-- `U = 9B - 1 = (16f - 5) / 3 = 89 + 1296t`. -/
def famU (t : ℕ) : ℕ := 89 + 1296 * t

/-- The expression denoted `TU` in the source notes: `8f - 2`. -/
def famTU (t : ℕ) : ℕ := 8 * famF t - 2

/-- The expression denoted `T^2U` in the source notes: `4f - 1`. -/
def famT2U (t : ℕ) : ℕ := 4 * famF t - 1

theorem sixteen_f_sub_two (t : ℕ) : 16 * famF t - 2 = 27 * famB t := by
  unfold famF famB; omega

theorem sixteen_f_sub_five (t : ℕ) : 16 * famF t - 5 = 3 * famU t := by
  unfold famF famU; omega

theorem U_eq (t : ℕ) : famU t = 9 * famB t - 1 := by
  unfold famU famB; omega

theorem B_mod_144 (t : ℕ) : famB t % 144 = 10 := by
  unfold famB; omega

theorem B_mod_3 (t : ℕ) : famB t % 3 = 1 := by
  unfold famB; omega

theorem U_mod_81 (t : ℕ) : famU t % 81 = 8 := by
  unfold famU; omega

theorem U_odd (t : ℕ) : Odd (famU t) := by
  refine ⟨648 * t + 44, ?_⟩
  unfold famU; omega

theorem U_add_one (t : ℕ) : famU t + 1 = 9 * famB t := by
  unfold famU famB; omega

theorem TU_eq (t : ℕ) : famTU t = 134 + 1944 * t := by
  unfold famTU famF; omega

theorem T2U_eq (t : ℕ) : famT2U t = 67 + 972 * t := by
  unfold famT2U famF; omega

theorem TU_add_one (t : ℕ) : famTU t + 1 = 27 * (5 + 72 * t) := by
  unfold famTU famF; omega

/-- Exact 3-adic valuation of `U + 1`, in elementary divisibility form. -/
theorem v3_U_add_one (t : ℕ) : 9 ∣ famU t + 1 ∧ ¬ 27 ∣ famU t + 1 := by
  constructor
  · exact ⟨famB t, by unfold famU famB; omega⟩
  · intro h
    unfold famU at h
    omega

/-- Exact 3-adic valuation of `TU + 1`, in elementary divisibility form. -/
theorem v3_TU_add_one (t : ℕ) : 27 ∣ famTU t + 1 ∧ ¬ 81 ∣ famTU t + 1 := by
  constructor
  · exact ⟨5 + 72 * t, by rw [TU_add_one]⟩
  · intro h
    rw [TU_add_one] at h
    omega

/-- Odd predecessor: `(2U - 1) / 3 = 6B - 1`, and it exceeds `B`. -/
theorem odd_pred (t : ℕ) :
    (2 * famU t - 1) / 3 = 6 * famB t - 1 ∧ famB t < (2 * famU t - 1) / 3 := by
  unfold famU famB
  constructor <;> omega

/-- Even predecessor: `2U = 18B - 2`, and it exceeds `B`. -/
theorem even_pred (t : ℕ) :
    2 * famU t = 18 * famB t - 2 ∧ famB t < 2 * famU t := by
  unfold famU famB
  constructor <;> omega

/-- The odd-predecessor value expressed without division. -/
theorem odd_pred_mul (t : ℕ) : 2 * famU t - 1 = 3 * (6 * famB t - 1) := by
  unfold famU famB; omega

/-- Rational ratio of the odd predecessor to `B` is `6 - 1/B`. -/
theorem odd_ratio (t : ℕ) :
    ((2 * (famU t : ℚ) - 1) / 3) / (famB t : ℚ) = 6 - 1 / (famB t : ℚ) := by
  have hB : (famB t : ℚ) ≠ 0 := by
    have : 0 < famB t := by unfold famB; omega
    exact_mod_cast ne_of_gt this
  have hU : (famU t : ℚ) = 9 * (famB t : ℚ) - 1 := by
    unfold famU famB; push_cast; ring
  rw [hU]
  field_simp
  ring

/-- Rational ratio of the even predecessor `2U` to `B` is `18 - 2/B`
(source stated 16; the corrected limit under the stated formulas is 18). -/
theorem even_ratio (t : ℕ) :
    (2 * (famU t : ℚ)) / (famB t : ℚ) = 18 - 2 / (famB t : ℚ) := by
  have hB : (famB t : ℚ) ≠ 0 := by
    have : 0 < famB t := by unfold famB; omega
    exact_mod_cast ne_of_gt this
  have hU : (famU t : ℚ) = 9 * (famB t : ℚ) - 1 := by
    unfold famU famB; push_cast; ring
  rw [hU]
  field_simp
  ring

/-- Bundled preamble CRT family arithmetic for every `t`. -/
theorem preamble_arithmetic (t : ℕ) :
    16 * famF t - 2 = 27 * famB t
    ∧ 16 * famF t - 5 = 3 * famU t
    ∧ famU t = 9 * famB t - 1
    ∧ famB t % 144 = 10
    ∧ famU t % 81 = 8
    ∧ Odd (famU t)
    ∧ famTU t = 8 * famF t - 2
    ∧ famT2U t = 4 * famF t - 1
    ∧ (9 ∣ famU t + 1 ∧ ¬ 27 ∣ famU t + 1)
    ∧ (27 ∣ famTU t + 1 ∧ ¬ 81 ∣ famTU t + 1)
    ∧ (2 * famU t - 1) / 3 = 6 * famB t - 1
    ∧ famB t < (2 * famU t - 1) / 3
    ∧ 2 * famU t = 18 * famB t - 2
    ∧ famB t < 2 * famU t := by
  refine ⟨sixteen_f_sub_two t, sixteen_f_sub_five t, U_eq t, B_mod_144 t, U_mod_81 t,
    U_odd t, rfl, rfl, v3_U_add_one t, v3_TU_add_one t,
    (odd_pred t).1, (odd_pred t).2, (even_pred t).1, (even_pred t).2⟩

end CollatzConjecture.PreambleCRT
