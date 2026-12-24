import Mathlib

namespace CollatzConjecture.AwFrontierEnergy

/-- Conditional core for the Aw frontier energy B-recursion growth.
Aw, B and the frontier are not defined in the part/thread, so the
recursion itself is an explicit hypothesis. Proved exactly: a
recursion B (n+1) <= r * B n with r >= 0 gives B n <= r^n * B 0 by
induction, and the additive variant B (n+1) <= B n + c gives
B n <= B 0 + n * c. -/
theorem recursion_growth {B : ℕ → ℚ} {r : ℚ} (hr : 0 ≤ r)
    (h : ∀ n, B (n + 1) ≤ r * B n) (hB : 0 ≤ B 0) :
    ∀ n, B n ≤ r ^ n * B 0 := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      calc B (k + 1) ≤ r * B k := h k
        _ ≤ r * (r ^ k * B 0) := by
            apply mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (k + 1) * B 0 := by ring

theorem recursion_additive {B : ℕ → ℚ} {c : ℚ}
    (h : ∀ n, B (n + 1) ≤ B n + c) :
    ∀ n, B n ≤ B 0 + n * c := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      calc B (k + 1) ≤ B k + c := h k
        _ ≤ (B 0 + k * c) + c := by linarith
        _ = B 0 + (k + 1 : ℕ) * c := by push_cast; ring

theorem growth_nonneg {B : ℕ → ℚ} {r : ℚ} (hr : 0 ≤ r)
    (h : ∀ n, B (n + 1) ≤ r * B n) (hB : 0 ≤ B 0) (n : ℕ) :
    B n ≤ r ^ n * B 0 :=
  recursion_growth hr h hB n

end CollatzConjecture.AwFrontierEnergy
