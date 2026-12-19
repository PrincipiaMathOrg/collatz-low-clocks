import Mathlib

/- Z transitions (lean-c452357a4c55, thinking-c, from n-55a21a03d5):
abstract rationals Z=192a-13b, tau=(18a-b)/b. CORRECTION to goal:
tau-7/32 = 3Z/(32b), NOT Z/(192b) (factor 18; a=b=1 gives 537/32
vs 179/192). Sign equivalence tau>=7/32 iff Z>=0 (b>0) is intact.
Letter Z-images and preservation margins exact. No reachability,
Y-invariant/C0(7) NOT established; abstract only. -/

namespace ZTransitions

theorem tau_sub (a b : ℚ) (hb : b ≠ 0) :
    (18 * a - b) / b - 7 / 32 = 3 * (192 * a - 13 * b) / (32 * b) := by
  field_simp
  ring

theorem goal_identity_false :
    (18 * 1 - 1 : ℚ) / 1 - 7 / 32 = 537 / 32
      ∧ (192 * 1 - 13 * 1 : ℚ) / (192 * 1) = 179 / 192
      ∧ (537 : ℚ) / 32 ≠ 179 / 192 := by
  norm_num

theorem tau_ge_iff (a b : ℚ) (hb : 0 < b) :
    7 / 32 ≤ (18 * a - b) / b ↔ 0 ≤ 192 * a - 13 * b := by
  rw [le_div_iff₀ hb]
  constructor <;> intro h <;> linarith

theorem z_H (a b : ℚ) :
    192 * (a / 2) - 13 * (b / 2) = (192 * a - 13 * b) / 2 := by ring

theorem z_D (a b : ℚ) :
    192 * (2 * a) - 13 * (2 * b) = 2 * (192 * a - 13 * b) := by ring

theorem z_O (a b : ℚ) :
    192 * ((3 * a + 1) / 2) - 13 * (3 * b / 2)
      = 3 * (192 * a - 13 * b) / 2 + 96 := by ring

theorem z_A (a b : ℚ) :
    192 * (4 * a + 1) - 13 * (4 * b) = 4 * (192 * a - 13 * b) + 192 := by ring

theorem z_I (a b : ℚ) :
    192 * ((2 * a - 1) / 3) - 13 * (2 * b / 3)
      = (2 * (192 * a - 13 * b) - 192) / 3 := by ring

theorem z_J (a b : ℚ) :
    192 * ((a - 1) / 4) - 13 * (b / 4)
      = ((192 * a - 13 * b) - 192) / 4 := by ring

theorem preserve_HDOA (Z : ℚ) (hZ : 0 ≤ Z) :
    0 ≤ Z / 2 ∧ 0 ≤ 2 * Z ∧ 0 ≤ 3 * Z / 2 + 96 ∧ 0 ≤ 4 * Z + 192 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem preserve_I_iff (Z : ℚ) :
    0 ≤ (2 * Z - 192) / 3 ↔ 96 ≤ Z := by
  constructor <;> intro h <;> linarith

theorem preserve_J_iff (Z : ℚ) :
    0 ≤ (Z - 192) / 4 ↔ 192 ≤ Z := by
  constructor <;> intro h <;> linarith

end ZTransitions
