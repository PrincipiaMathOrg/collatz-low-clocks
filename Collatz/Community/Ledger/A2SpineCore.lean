import Mathlib

namespace A2Spine

theorem class_density :
    (1232 : ℚ) / 32768 = 77 / 2048 ∧ (1232 : ℚ) / 32768 < 4 / 100 ∧
    1232 < 32768 ∧ 32768 = 2 ^ 15 := by
  norm_num

theorem sharp_residue_valuation :
    ¬ (4096 ∣ 11866) ∧ 11866 = 2 * 5933 ∧ Odd 5933 ∧
    11866 % 32768 = 11866 := by
  refine ⟨by decide, by norm_num, ⟨2966, by norm_num⟩, by norm_num⟩

theorem threshold {H : ℕ} (hH : 13 ≤ H) :
    12 < H ∧ 2 ^ 13 ≤ 2 ^ H ∧ 8192 ≤ 2 ^ H := by
  refine ⟨by omega, Nat.pow_le_pow_right (by norm_num) hH, ?_⟩
  have := Nat.pow_le_pow_right (n := 2) (by norm_num) hH
  norm_num at this ⊢
  exact this

theorem spine_package {A2Free A4Populated : Prop} {H : ℕ}
    (hA2 : 13 ≤ H → A2Free) (hA4 : ∀ _ : ℕ, A4Populated) (hH : 13 ≤ H) :
    A2Free ∧ A4Populated ∧ (1232 : ℚ) / 32768 = 77 / 2048 ∧ 8192 ≤ 2 ^ H := by
  exact ⟨hA2 hH, hA4 H, class_density.1, (threshold hH).2.2⟩

end A2Spine
