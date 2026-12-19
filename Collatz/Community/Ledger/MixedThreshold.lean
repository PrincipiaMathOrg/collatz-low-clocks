import Mathlib.Tactic

namespace MixedThreshold

theorem threshold_eq : 288 * (81 * 2 ^ 130) = 729 * 2 ^ 135 := by ring

theorem iff_threshold (h : ℕ) (he : Even h) :
    729 * 2 ^ 135 < 82 + 288 * h ↔ 81 * 2 ^ 130 ≤ h := by
  obtain ⟨k, hk⟩ := he
  constructor <;> intro hh <;> omega

end MixedThreshold
