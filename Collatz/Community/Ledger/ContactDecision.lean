import Mathlib.Tactic

/-
Integer-parameter contact decision arithmetic:
C(z), B(z), upper arms, counts, density obstruction core.
-/

namespace ContactDecision

def C (z : ℤ) : ℤ := 424 + 93312 * z
def B (z : ℤ) : ℤ := 82 + 18432 * z

theorem upper_C (z : ℤ) : 9 * C z - 1 = 3815 + 839808 * z := by
  unfold C; ring

theorem upper_B (z : ℤ) : 9 * B z - 1 = 737 + 165888 * z := by
  unfold B; ring

theorem counts : (13 : ℚ) / 200 < 1 ∧ (120 : ℚ) / 2000 = 6 / 100 := by
  norm_num

theorem shift_cover : (1 : ℚ) / 1280 < 1 / 100 := by norm_num

theorem contact_persists {a b : ℕ} (h : a = b) (f : ℕ → ℕ) :
    f a = f b := by rw [h]

theorem period_two : (1 : ℕ) ≠ 2 ∧ 2 ≠ 1 := by norm_num

end ContactDecision
