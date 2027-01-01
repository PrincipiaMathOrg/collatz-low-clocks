import Mathlib

/- beta transition + entry arithmetic (lean-a90802e32346, from
n-b101e4083b / n-ddf3f72957): abstract arithmetic only.
beta a X = (a + 1/3)/X with X standing for 2^m. No reachability
claim; the 2-adic class bound is NOT established. -/

namespace BetaTransition

noncomputable def beta (a X : ℚ) : ℚ := (a + 1 / 3) / X

theorem H_beta (a X : ℚ) (hX : X ≠ 0) :
    beta (a / 2) (X / 2) = beta a X + 1 / (3 * X) := by
  have hR : beta a X + 1 / (3 * X) = (a + 2 / 3) / X := by
    unfold beta
    rw [← div_div, ← add_div]
    congr 1
    ring
  rw [hR]
  unfold beta
  rw [div_eq_div_iff (div_ne_zero hX (by norm_num)) hX]
  ring

theorem D_beta (a X : ℚ) (hX : X ≠ 0) :
    beta (2 * a) (2 * X) = beta a X - 1 / (6 * X) := by
  have hR : beta a X - 1 / (6 * X) = (a + 1 / 6) / X := by
    unfold beta
    rw [← div_div, ← sub_div]
    congr 1
    ring
  rw [hR]
  unfold beta
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hX) hX]
  ring

theorem O_beta (a X : ℚ) (hX : X ≠ 0) :
    beta ((3 * a + 1) / 2) (2 * X) = 3 / 4 * beta a X + 1 / (6 * X) := by
  have hR : 3 / 4 * beta a X + 1 / (6 * X) = ((9 * a + 5) / 12) / X := by
    unfold beta
    rw [← mul_div_assoc, ← div_div, ← add_div]
    congr 1
    ring
  rw [hR]
  unfold beta
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hX) hX]
  ring

theorem A_beta (a X : ℚ) (hX : X ≠ 0) :
    beta (4 * a + 1) (4 * X) = beta a X := by
  unfold beta
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hX) hX]
  ring

theorem I_beta (a X : ℚ) (hX : X ≠ 0) :
    beta ((2 * a - 1) / 3) (X / 2) = 4 / 3 * beta a X - 4 / (9 * X) := by
  have hR : 4 / 3 * beta a X - 4 / (9 * X) = (4 * a / 3) / X := by
    unfold beta
    rw [← mul_div_assoc, ← div_div, ← sub_div]
    congr 1
    ring
  rw [hR]
  unfold beta
  rw [div_eq_div_iff (div_ne_zero hX (by norm_num)) hX]
  ring

theorem J_beta (a X : ℚ) (hX : X ≠ 0) :
    beta ((a - 1) / 4) (X / 4) = beta a X := by
  unfold beta
  rw [div_eq_div_iff (div_ne_zero hX (by norm_num)) hX]
  ring

/-- O-valid margin is exactly beta >= 1/24, i.e. a >= X/24 - 1/3. -/
theorem margin_iff (a X : ℚ) (hX : 0 < X) :
    1 / 24 ≤ beta a X ↔ X / 24 - 1 / 3 ≤ a := by
  unfold beta
  rw [le_div_iff₀ hX]
  constructor <;> intro h <;> linarith

/-- I-entry is free from P a >= X/32: post-I beta >= 1/24. -/
theorem I_entry_of_P (a X : ℚ) (hX : 0 < X) (hP : X / 32 ≤ a) :
    1 / 24 ≤ beta ((2 * a - 1) / 3) (X / 2) := by
  unfold beta
  rw [le_div_iff₀ (by linarith : (0 : ℚ) < X / 2)]
  linarith

/-- H-entry needs exactly beta >= 1/24 - 1/(3X) pre-H. -/
theorem H_entry_iff (a X : ℚ) (hX : X ≠ 0) :
    1 / 24 ≤ beta (a / 2) (X / 2) ↔ 1 / 24 - 1 / (3 * X) ≤ beta a X := by
  rw [H_beta a X hX]
  constructor <;> intro h <;> linarith

/-- O-entry needs only a >= (X/2 - 5)/9, weaker than pre O-margin. -/
theorem O_entry_iff (a X : ℚ) (hX : 0 < X) :
    1 / 24 ≤ beta ((3 * a + 1) / 2) (2 * X) ↔ (X / 2 - 5) / 9 ≤ a := by
  rw [margin_iff _ _ (by linarith : (0 : ℚ) < 2 * X)]
  constructor <;> intro h <;> linarith

/-- A and J preserve the margin from an O-valid pre-state. -/
theorem A_entry (a X : ℚ) (hX : X ≠ 0) (h : 1 / 24 ≤ beta a X) :
    1 / 24 ≤ beta (4 * a + 1) (4 * X) := by
  rw [A_beta a X hX]; exact h

theorem J_entry (a X : ℚ) (hX : X ≠ 0) (h : 1 / 24 ≤ beta a X) :
    1 / 24 ≤ beta ((a - 1) / 4) (X / 4) := by
  rw [J_beta a X hX]; exact h

end BetaTransition
