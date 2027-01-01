import Mathlib

/- m-coordinate P preservation except O (lean-54a72b44de2e, from
n-ddf3f72957): abstract arithmetic only. x stands for 2^(m-5),
P is a >= x. No reachability claim; C0(7) receiver NOT decided. -/

namespace MCoordPPreservation

/-- Tau bound in ratio form is P: a/b >= (1/32)(4/3)^n iff a >= x,
given x = (b/32)(4/3)^n (the m = i + 2n identity) and b > 0. -/
theorem tau_iff_P (a b x : ℚ) (n : ℕ) (hb : 0 < b)
    (hx : x = b / 32 * (4 / 3) ^ n) :
    (1 / 32) * (4 / 3) ^ n ≤ a / b ↔ x ≤ a := by
  rw [hx, le_div_iff₀ hb]
  constructor <;> intro h <;> linarith [h]

/-- P plus p = 27a - 2b <= 0 forces n <= 3: for n >= 4 the ratio
bound (1/32)(4/3)^n >= 8/81 > 2/27 contradicts 27a <= 2b. -/
theorem n_le_three (a b : ℚ) (n : ℕ) (hb : 0 < b)
    (hP : b / 32 * (4 / 3) ^ n ≤ a) (hp : 27 * a ≤ 2 * b) : n ≤ 3 := by
  by_contra hn
  push_neg at hn
  have hpow : (4 / 3 : ℚ) ^ 4 ≤ (4 / 3) ^ n :=
    pow_le_pow_right₀ (by norm_num) hn
  have h1 : b / 32 * (4 / 3 : ℚ) ^ 4 ≤ b / 32 * (4 / 3) ^ n := by
    apply mul_le_mul_of_nonneg_left hpow
    positivity
  norm_num at h1
  linarith

/-- n = 3 case: P and p <= 0 force a = 2b/27 exactly; with
b = 27 * t (t = 2^i) this is a = 2t = 2^(i+1). -/
theorem n_three_forces (a b t : ℚ) (hP : b / 32 * (4 / 3 : ℚ) ^ 3 ≤ a)
    (hp : 27 * a ≤ 2 * b) (hb : b = 27 * t) : a = 2 * t := by
  norm_num at hP
  linarith

/-- n = 2 case: P gives t := 18a - b >= 0. -/
theorem n_two_t_nonneg (a b : ℚ) (hP : b / 32 * (4 / 3 : ℚ) ^ 2 ≤ a) :
    0 ≤ 18 * a - b := by
  norm_num at hP
  linarith

/-- H: a = 2a', x = 2x' preserves P. -/
theorem H_pres (a' x' : ℚ) (hP : 2 * x' ≤ 2 * a') : x' ≤ a' := by linarith

/-- D: a' = 2a, x' = 2x preserves P. -/
theorem D_pres (a x : ℚ) (hP : x ≤ a) : 2 * x ≤ 2 * a := by linarith

/-- A: a' = 4a + 1, x' = 4x preserves P. -/
theorem A_pres (a x : ℚ) (hP : x ≤ a) : 4 * x ≤ 4 * a + 1 := by linarith

/-- I: a' = (2a - 1)/3, x' = x/2 preserves P when x >= 2 (m >= 6). -/
theorem I_pres_of_x_ge_two (a x : ℚ) (hP : x ≤ a) (hx : 2 ≤ x) :
    x / 2 ≤ (2 * a - 1) / 3 := by linarith

/-- I small case: a' >= 1 and x <= 2 (m <= 6) gives P'. -/
theorem I_pres_small (a x : ℚ) (ha' : 1 ≤ (2 * a - 1) / 3) (hx : x ≤ 2) :
    x / 2 ≤ (2 * a - 1) / 3 := by linarith

/-- J integer case: a = 4a' + 1, x = 4k (m >= 7) and P give a' >= k. -/
theorem J_pres_int (a' k : ℤ) (hP : 4 * k ≤ 4 * a' + 1) : k ≤ a' := by omega

/-- J small case: a' >= 1 and x <= 4 (m <= 7) gives P' a' >= x/4. -/
theorem J_pres_small (a' x : ℚ) (ha' : 1 ≤ a') (hx : x ≤ 4) :
    x / 4 ≤ a' := by linarith

/-- O is the exception: a' = (3a + 1)/2, x' = 2x, and P' holds iff
a >= (4x - 1)/3, i.e. a >= (2^(m-3) - 1)/3. -/
theorem O_iff (a x : ℚ) : 2 * x ≤ (3 * a + 1) / 2 ↔ (4 * x - 1) / 3 ≤ a := by
  constructor <;> intro h <;> linarith

/-- P alone does not imply the O margin: a = 129, x = 128 satisfies
P but O gives a' = 194 < 256 = 2x. -/
theorem P_not_imply_O : (128 : ℚ) ≤ 129 ∧ ¬ (2 * 128 ≤ (3 * 129 + 1) / 2) := by
  norm_num

end MCoordPPreservation
