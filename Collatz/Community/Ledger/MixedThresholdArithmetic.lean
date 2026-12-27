import Mathlib.Tactic

namespace CollatzConjecture.MixedThresholdArithmetic

theorem mixed_threshold {h : ℕ} (heven : h % 2 = 0) :
    729 * 2 ^ 135 < 82 + 288 * h ↔ 81 * 2 ^ 130 ≤ h := by
  constructor
  · intro hlt
    by_contra hnot
    push_neg at hnot
    have hle : h ≤ 81 * 2 ^ 130 - 1 := by omega
    have h2 : 288 * h ≤ 288 * (81 * 2 ^ 130 - 1) :=
      Nat.mul_le_mul_left 288 hle
    have h3 : (288 : ℕ) * (81 * 2 ^ 130) = 729 * 2 ^ 135 := by ring
    omega
  · intro hge
    have h2 : 288 * (81 * 2 ^ 130) ≤ 288 * h :=
      Nat.mul_le_mul_left 288 hge
    have h3 : (288 : ℕ) * (81 * 2 ^ 130) = 729 * 2 ^ 135 := by ring
    omega

end CollatzConjecture.MixedThresholdArithmetic
