import Mathlib

namespace CollatzConjecture.LetterTransition9348

/-- The affine-node invariant `s = 27a - 2b` (note n-00123f4fbb).
Abstract algebra only: no reachability or invariant claim. -/
def s (a b : ℚ) : ℚ := 27 * a - 2 * b

theorem s_H (a b : ℚ) : s (a / 2) (b / 2) = s a b / 2 := by
  unfold s; ring

theorem s_D (a b : ℚ) : s (2 * a) (2 * b) = 2 * s a b := by
  unfold s; ring

theorem s_O (a b : ℚ) : s ((3 * a + 1) / 2) (3 * b / 2) = (3 * s a b + 27) / 2 := by
  unfold s; ring

theorem s_I (a b : ℚ) : s ((2 * a - 1) / 3) (2 * b / 3) = (2 * s a b - 27) / 3 := by
  unfold s; ring

theorem s_A (a b : ℚ) : s (4 * a + 1) (4 * b) = 4 * s a b + 27 := by
  unfold s; ring

theorem s_J (a b : ℚ) : s ((a - 1) / 4) (b / 4) = (s a b - 27) / 4 := by
  unfold s; ring

/-- Integer form: `27a - 2b = 0` forces `a` even. -/
theorem even_of_s_eq_zero {a b : ℤ} (h : 27 * a - 2 * b = 0) : Even a :=
  ⟨b - 13 * a, by omega⟩

/-- Integer letter maps under the respective divisibility hypotheses,
stated with the divided coordinates as explicit witnesses. -/
theorem s_H_int {a b a' b' : ℤ} (ha : a = 2 * a') (hb : b = 2 * b') :
    27 * a' - 2 * b' = (27 * a - 2 * b) / 2 := by omega

theorem s_O_int {a b a' b' : ℤ} (ha : 3 * a + 1 = 2 * a') (hb : 3 * b = 2 * b') :
    2 * (27 * a' - 2 * b') = 3 * (27 * a - 2 * b) + 27 := by omega

theorem s_I_int {a b a' b' : ℤ} (ha : 2 * a - 1 = 3 * a') (hb : 2 * b = 3 * b') :
    3 * (27 * a' - 2 * b') = 2 * (27 * a - 2 * b) - 27 := by omega

theorem s_J_int {a b a' b' : ℤ} (ha : a - 1 = 4 * a') (hb : b = 4 * b') :
    4 * (27 * a' - 2 * b') = (27 * a - 2 * b) - 27 := by omega

end CollatzConjecture.LetterTransition9348
