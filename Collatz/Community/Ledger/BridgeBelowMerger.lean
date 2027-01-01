import Mathlib.Tactic

namespace BridgeBelowMerger

theorem bridge_iff (P : ℕ → Prop) (B : ℕ)
    (h1 : P B → P (9 * B - 1)) (h2 : P (9 * B - 1) → P B) :
    P B ↔ P (9 * B - 1) := ⟨h1, h2⟩

theorem nine_mul_sub_one (B : ℕ) (hB : 1 ≤ B) :
    9 * B - 1 + 1 = 9 * B := by omega

end BridgeBelowMerger
